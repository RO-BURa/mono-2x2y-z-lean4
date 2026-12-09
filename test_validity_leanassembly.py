"""Same stress test as test_relaxation_validity.py, but for the assembly that was exported to Lean
(NORM_BITS=32, GAMMA_BITS=30 on certD_small.json): F(g) >= 1/8 + C + n^T Q n for colourings that are
not constant on the SDP cells."""
import sys
import verifyD
verifyD.NORM_BITS = 32
verifyD.GAMMA_BITS = 30
sys.argv = ["test_relaxation_validity.py", "certificates/certD_2_2_1_far_small.json", "4", "6"]
exec(open("test_relaxation_validity.py").read())
