# A cone for all products at six sites

At five free bits the two letters $A,B$ and comparison matrix $G$ of the [word test](../words/README.md) have dimension 32. The [data](six.json) give a rational cone with 793 generators. The cone is invariant under both letters. The pairing with $G$ is nonnegative between any two vectors in the cone.

The [integer check](verify.py) uses Python's standard library. From the repository root run

~~~sh
nice -n 10 python3 -B extensions/six/verify.py
~~~

Compare with the [output](six.log). The checker constructs the operators by applying the signed charge in the computational basis. It verifies all 1,586 representations and all 628,849 ordered pairings. Exactly six pairings vanish. This finite calculation uses no floating point arithmetic.

## Data and argument

The first array in the JSON file contains the vectors $r_i$, with the first bit of the recursion most significant. Indices start at zero. The next two arrays give the representations for $A$ and $B$, respectively. A record $[q,[(a_1,j_1),\ldots,(a_k,j_k)]]$ in position $i$ of the table for $A$ means

$$
q A r_i=\sum_h a_h r_{j_h},\qquad q>0,\quad a_h\ge 0.
$$

The same convention applies to $B$. Because $r_0$ is the vacuum, applying any finite word to it gives a nonnegative rational combination of the generators. Pair two such combinations and expand by bilinearity. Each summand is a nonnegative coefficient times one of the tested pairings. This proves the test without a cutoff on the product length.

[ProductClosure](../words/ProductClosure.lean) formalizes this general argument. The data check above is a separate integer computation. [Smaller examples](../rays/README.md) include their data checks in Lean. A construction for arbitrarily many sites remains open.
