import KimPark42.Producer

namespace KimPark.Fast

/- Closed witnesses generated locally. Each test is checked inside
the Lean kernel. Serial elaboration keeps peak memory predictable. -/
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def table0 : Rec.Model := dataFor% 0

theorem init0 : initial table0 0 = true := by decide +kernel
theorem forest0 : forestTest table0 0 = true := by decide +kernel
theorem group0 : allGroups table0 0 = true := by decide +kernel
#print axioms group0

def table3 : Rec.Model := dataFor% 3

theorem init3 : initial table3 3 = true := by decide +kernel
theorem forest3 : forestTest table3 3 = true := by decide +kernel
theorem group3 : allGroups table3 3 = true := by decide +kernel
theorem sep3 : separation table3 table3 3 3 = true := by decide +kernel
#print axioms group3

def table4 : Rec.Model := dataFor% 4

theorem init4 : initial table4 4 = true := by decide +kernel
theorem forest4 : forestTest table4 4 = true := by decide +kernel
theorem group4 : allGroups table4 4 = true := by decide +kernel
theorem sep4 : separation table4 table4 4 4 = true := by decide +kernel
#print axioms group4

def table5 : Rec.Model := dataFor% 5

theorem init5 : initial table5 5 = true := by decide +kernel
theorem forest5 : forestTest table5 5 = true := by decide +kernel
theorem group5 : allGroups table5 5 = true := by decide +kernel
theorem sep5 : separation table5 table5 5 5 = true := by decide +kernel
#print axioms group5

def table6 : Rec.Model := dataFor% 6

theorem init6 : initial table6 6 = true := by decide +kernel
theorem forest6 : forestTest table6 6 = true := by decide +kernel
theorem group6 : allGroups table6 6 = true := by decide +kernel
theorem sep6 : separation table6 table6 6 6 = true := by decide +kernel
#print axioms group6

def table7 : Rec.Model := dataFor% 7

theorem init7 : initial table7 7 = true := by decide +kernel
theorem forest7 : forestTest table7 7 = true := by decide +kernel
theorem group7 : allGroups table7 7 = true := by decide +kernel
theorem sep7 : separation table7 table7 7 7 = true := by decide +kernel
#print axioms group7

def table8 : Rec.Model := dataFor% 8

theorem init8 : initial table8 8 = true := by decide +kernel
theorem forest8 : forestTest table8 8 = true := by decide +kernel
theorem group8 : allGroups table8 8 = true := by decide +kernel
theorem sep8 : separation table8 table0 8 0 = true := by decide +kernel
#print axioms group8

end KimPark.Fast
