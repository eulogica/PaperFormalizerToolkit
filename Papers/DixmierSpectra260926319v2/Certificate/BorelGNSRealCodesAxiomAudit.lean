module

import Papers.DixmierSpectra260926319v2.Certificate.BorelGNSRealCodes

/-! Executable dependency audit for well-founded real codes and the GNS application. -/

open Papers.DixmierSpectra260926319v2.Certificate
open Papers.DixmierSpectra260926319v2.Certificate.BorelRealCode

#print axioms labelsOfReal_serialize
#print axioms DenotesAt.mem_iff_of_generatorAgreement
#print axioms Represents.unique
#print axioms Represents.measurableSet
#print axioms exists_realCode_of_generateFrom
#print axioms hasRealCode_iff_measurableSet
#print axioms hasRealCode_graph
#print axioms hasRealCodes_unitalGNS
#print axioms hasRealCodes_nonunitalGNS
