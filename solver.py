import pandas as pd
from minizinc import Instance, Model, Solver
from functools import reduce
road_def_cs = Model("./road_def.mzn")
solver = Solver.lookup("chuffed")
instance = Instance(solver, road_def_cs)

folder_path = "instances_small/5_2/"
items_df = pd.read_csv(f"{folder_path}input_items.csv", sep=';')
params_df = pd.read_csv(f"{folder_path}input_parameters.csv", sep=';')
trucks_df = pd.read_csv(f"{folder_path}input_trucks.csv", sep=';')


no_trucks = len(trucks_df)

instance["DIST_ITEMS"] = len(items_df["Number of items"].to_list())
instance["NO_TRUCKS"] = no_trucks
instance["NO_STACKS"] = reduce(lambda acc, x: acc + x, items_df["Number of items"].to_list())  # We need an upper-bound (and you can't have more stacks than items so it seems reasonable)

# I need to assign items to stackability codes 
stack_codes = items_df["Stackability code"].drop_duplicates().to_list()
stack_code_map = {k:v+1 for k, v in zip(stack_codes, list(range(len(stack_codes))))}

# Item parameters
instance["item_lengths"] = items_df["Length"].tolist()
instance["item_widths"] = items_df["Width"].tolist()
instance["item_heights"] = items_df["Height"].tolist()
instance["item_stack_codes"] = [stack_code_map[items_df["Stackability code"].to_list()[x]] for x in range(len(items_df["Stackability code"].to_list()))]
instance["item_qty"] = items_df["Number of items"].to_list() 

# Truck parameters
instance["truck_lengths"] = trucks_df["Length"].to_list()
instance["truck_widths"] = trucks_df["Width"].to_list()
instance["truck_heights"] = trucks_df["Height"].to_list()

# Run the model
result = instance.solve()
print(result)

