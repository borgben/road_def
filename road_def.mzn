include "diffn_nonstrict.mzn";

int: DIST_ITEMS; 
array[1..DIST_ITEMS] of int: item_lengths; 
array[1..DIST_ITEMS] of int: item_widths; 
array[1..DIST_ITEMS] of int: item_heights;
array[1..DIST_ITEMS] of int: item_stack_codes;
array[1..DIST_ITEMS] of int: item_qty;

int: NO_TRUCKS; 
array[1..NO_TRUCKS] of int: truck_lengths; 
array[1..NO_TRUCKS] of int: truck_widths; 
array[1..NO_TRUCKS] of int: truck_heights;

int: NO_STACKS;

array[1..DIST_ITEMS, 1..NO_STACKS] of var 0..max(item_qty): stack_assign_qty;

% Lets constrain such that the sum of item_quantities across stacks == item_qty
constraint forall(i in 1..DIST_ITEMS) (
    sum(s in 1..NO_STACKS)(stack_assign_qty[i, s]) = item_qty[i]
);

% Lets constrain such that items in the same stack share the same stackability code 
constraint forall(s in 1..NO_STACKS, i, j in 1..DIST_ITEMS where i < j) (
    (stack_assign_qty[i, s] > 0 /\ stack_assign_qty[j, s] > 0) ->
    (item_stack_codes[i] == item_stack_codes[j])
);

% Basic global constraint for stack height (not paying attention to nesting height).
constraint forall(s in 1..NO_STACKS)(
    sum(i in 1..DIST_ITEMS)(stack_assign_qty[i, s]*(item_heights[i])) <= max(truck_heights)
);

array[1..NO_STACKS] of var 0..max(item_lengths): stack_lengths; 
array[1..NO_STACKS] of var 0..max(item_widths): stack_widths;
array[1..NO_STACKS] of var 0..1: stack_orientation;
array[1..NO_STACKS] of var 0..1: stack_used;

% Lets constrain stack_lengths and widths (this should come as a natural side-effect of our stackability constraint)
constraint forall(s in 1..NO_STACKS, i in 1..DIST_ITEMS) (
    stack_assign_qty[i, s] > 0 -> stack_lengths[s] == item_lengths[i] /\ stack_widths[s] == item_widths[i]
);

constraint forall(s in 1..NO_STACKS) (
    stack_lengths[s] > 0 -> stack_used[s] == 1 
);

array[1..NO_STACKS] of var 1..NO_TRUCKS: stack_assign;
array[1..NO_STACKS] of var 0..max(truck_lengths): stack_origin_x;
array[1..NO_STACKS] of var 0..max(truck_widths): stack_origin_y;
array[1..NO_STACKS] of var 0..max(item_lengths): stack_dx = [stack_lengths[s] * (1 - stack_orientation[s]) + stack_widths[s]*stack_orientation[s] | s in 1..NO_STACKS];
array[1..NO_STACKS] of var 0..max(item_lengths): stack_dy  = [stack_widths[s] * (1 - stack_orientation[s]) + stack_lengths[s]*stack_orientation[s] | s in 1..NO_STACKS];



% Lets constrain such that the height of the stacks is less than the height of the assigned truck 
constraint forall(s in 1..NO_STACKS)(
    stack_used[s] == 1 -> sum(i in 1..DIST_ITEMS)(stack_assign_qty[i, s]*(item_heights[i])) <= truck_heights[stack_assign[s]] 
);

constraint forall(s in 1..NO_STACKS)(
    stack_used[s] == 1 -> stack_origin_x[s] + stack_dx[s] <= truck_lengths[stack_assign[s]] /\ stack_origin_y[s] + stack_dy[s] <= truck_widths[stack_assign[s]]
);

% Testing out diffn_nonstrict
array[1..NO_TRUCKS, 1..NO_STACKS] of var 0..max(truck_lengths):x_t;
array[1..NO_TRUCKS, 1..NO_STACKS] of var 0..max(truck_widths): y_t;
array[1..NO_TRUCKS, 1..NO_STACKS] of var 0..max(item_lengths): dx_t;
array[1..NO_TRUCKS, 1..NO_STACKS] of var 0..max(item_lengths): dy_t;

% If stack s belongs to truck t assign the true coordinates & dimensions. Otherwise (0,0) 
constraint
forall(t in 1..NO_TRUCKS, s in 1..NO_STACKS)(
    (stack_assign[s] == t ->
        x_t[t,s] = stack_origin_x[s] /\
        y_t[t,s] = stack_origin_y[s] /\
        dx_t[t,s] = stack_dx[s]      /\
        dy_t[t,s] = stack_dy[s]
    )
    /\
    (stack_assign[s] != t ->
        x_t[t,s] = 0  /\
        y_t[t,s] = 0  /\
        dx_t[t,s] = 0 /\
        dy_t[t,s] = 0
    )
);


% Lets constrain such that stacks must lie completely within the confines of the truck bed. 
constraint forall(t in 1..NO_TRUCKS)(
    diffn_nonstrict(
        [x_t[t,s] | s in 1..NO_STACKS], 
        [y_t[t,s] | s in 1..NO_STACKS], 
        [dx_t[t,s] | s in 1..NO_STACKS],
        [dy_t[t,s] | s in 1..NO_STACKS]
    )
);


% Lets factor in adjacency
predicate adjacent(
    var int: a_x, var int: a_y, var int:a_dx, var int: a_dy, 
    var int: b_x, var int: b_y, var int:b_dx, var int: b_dy
) = (a_x + a_dx = b_x /\ a_y <= b_y + b_dy /\ a_y + a_dy >= b_y);


constraint forall(s in 1..NO_STACKS)(
    exists(s1 in 1..NO_STACKS where s1 != s /\ stack_assign[s1] = stack_assign[s]) (
        stack_origin_x[s] == 0 
        \/
        adjacent(
            stack_origin_x[s], stack_origin_y[s], stack_dx[s], stack_dy[s],
            stack_origin_x[s1], stack_origin_y[s1], stack_dx[s1], stack_dy[s1]
        ) 
        \/
        adjacent(
            stack_origin_x[s1], stack_origin_y[s1], stack_dx[s1], stack_dy[s1],
            stack_origin_x[s], stack_origin_y[s], stack_dx[s], stack_dy[s]
        )
    )
);

solve :: int_search(
  [stack_assign_qty[i,s]| i in 1..DIST_ITEMS, s in 1..NO_STACKS] ++ 
  [stack_origin_x[s] | s in 1..NO_STACKS] ++
  [stack_origin_y[s] | s in 1..NO_STACKS] ++
  [stack_assign[s] | s in 1..NO_STACKS],
  first_fail, indomain_min, complete
) satisfy;
% output ["stack_assign_qty = ", show(stack_assign_qty), "\n"];
