import TorCertificate

/-! Concrete representatives. All tests reduce by kernel computation. -/
namespace TorusSix
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000

def sites1 : List Pt :=
  [(0,0),(1,0)]

theorem has1 : Has 1 2 :=
  build (L:=sites1) (by decide) rfl (by decide) (by decide)

def sites2 : List Pt :=
  [(0,0),(0,1),(1,0),(1,1)]

theorem has2 : Has 2 4 :=
  build (L:=sites2) (by decide) rfl (by decide) (by decide)

def sites3 : List Pt :=
  [(1,0),(0,1),(2,0),(0,2)]

theorem has3 : Has 3 4 :=
  build (L:=sites3) (by decide) rfl (by decide) (by decide)

def sites6 : List Pt :=
  [(2,0),(4,0),(0,5),(0,1),(5,2),(1,4),(5,1),(1,5)]

theorem has6 : Has 6 8 :=
  build (L:=sites6) (by decide) rfl (by decide) (by decide)

def sites9 : List Pt :=
  [(0,0),(0,1),(1,3),(1,4),(2,3),(2,4)]

theorem has9 : Has 9 6 :=
  build (L:=sites9) (by decide) rfl (by decide) (by decide)

def sites18 : List Pt :=
  [(0,0),(4,12),(2,12),(0,1),(4,13),(2,13),(5,2),(1,2),(5,17),(1,5)]

theorem has18 : Has 18 10 :=
  build (L:=sites18) (by decide) rfl (by decide) (by decide)

def sites36 : List Pt :=
  [(0,30),(4,0),(2,0),(0,31),(4,1),(2,1),(3,6),(1,12),(5,24),(3,7),(1,13),(5,25)]

theorem has36 : Has 36 12 :=
  build (L:=sites36) (by decide) rfl (by decide) (by decide)

def sites54 : List Pt :=
  [(0,0),(4,36),(2,36),(0,3),(4,39),(2,39),(3,28),(1,10),(5,10),(3,31),(1,13),(5,13)]

theorem has54 : Has 54 12 :=
  build (L:=sites54) (by decide) rfl (by decide) (by decide)

end TorusSix
