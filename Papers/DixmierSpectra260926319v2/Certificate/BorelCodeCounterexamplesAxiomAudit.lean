module

import Papers.DixmierSpectra260926319v2.Certificate.BorelCodeCounterexamples

/-! Executable dependency audit for Borel-tree validity and truth reals. -/

open Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode

#print axioms exists_infiniteBranchFrom_of_not_acc
#print axioms acc_iff_forall_not_infiniteBranchFrom
#print axioms DenotesAt.exists_truthAssignment
#print axioms DenotesAt.truthAssignment_iff_mem
#print axioms Represents.mem_iff_exists_truthAssignment
#print axioms Represents.not_mem_iff_exists_truthAssignment
#print axioms activePath_append
#print axioms reachableFrom_iff_exists_activePath
#print axioms truthAssignment_iff_finitePaths
#print axioms exists_denotesAt_of_acc
#print axioms exists_represents_iff_forall_not_infiniteBranch
#print axioms Represents.subset_iff_no_truthCounterexample
