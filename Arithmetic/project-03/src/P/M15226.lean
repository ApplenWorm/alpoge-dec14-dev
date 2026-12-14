module
public import P.M39842
public import P.M48751

@[expose] public section

noncomputable section
namespace w439130.V.w121505

theorem w413996 : w817898 := by
  intro hS F _ 𝒢 a X L ι _ y P hs ha hX hι hy hP
  exact ⟨(w921950 𝒢.z y (fun l => (hy l).1) P).1,
    (hS a X L 𝒢.s 𝒢.K ι 𝒢.T y 𝒢.basis hs ha hX hι fun l => (hy l).2).1 P hP⟩

end w439130.V.w121505
