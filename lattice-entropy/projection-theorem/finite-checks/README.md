# Reproducing the finite entropy checks

Run the commands below in this directory with Python 3 and NumPy. Entropy and mutual information use natural logarithms. The dimension-three cube enumeration uses exact integer directions and rational ranks. Unless indicated, the entropy calculation uses ordinary floating point. Residuals close to machine precision are subject to cancellation. The high-precision dust test accumulates integer weights and uses decimal logarithms. The symmetry-restricted orbit enumeration is available as a slower supplementary search.

~~~sh
python3 thresholds.py
python3 generic_points.py
python3 biased_cube.py
python3 signed_coordinates.py
python3 sample_pairs.py
python3 erasure.py
python3 dust.py
python3 dust_limit.py
python3 sidon.py
python3 zero_tests.py
python3 partition_search.py a
python3 symmetric_partitions.py
~~~

The signed-coordinate program enumerates four inputs directly. The sample-pair program instead constructs conditional convolution tables and uses them to evaluate candidate labeling costs. The standard-library projection checks use fixed seeds. The best cost among labels searched bounds the unrestricted minimum from above. Only an enumeration of all partitions of the original support gives its exact optimum up to floating-point error. The erasure example enumerates all five. [Threshold bounds](../threshold-bounds.md) · [Stopping conditions](../stopping-conditions.md) · [Recomputed output](results.txt)
