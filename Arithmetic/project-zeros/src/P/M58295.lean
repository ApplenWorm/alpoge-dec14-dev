module
public import P.M54015
public import P.M10891
public import P.M60539
public import P.M90368

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace w920300.w196431

open w357961 w883580.Field w920300.w196431.v556251

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : w322504.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : v640539 𝔽 O M P 𝔓) {κ κ' : Type} [Fintype κ] [Fintype κ']

theorem w421547 {ι : Type} (f : κ → ι) : w996693 O f = tov129527 (w996693 ℤ f) := by
  ext k i
  simp [w996693, tov129527, Matrix.map_apply, apply_ite]

theorem w349090 (U : B.w874907.tov747052.Sub Unit) : B.iso κ (U.pow κ) = (B.iso Unit U).pow κ := by
  rw [v747052.Sub.v795506, v747052.Sub.v795506, map_finset_inf]
  refine Finset.inf_congr rfl fun i _ => ?_
  rw [Function.comp_apply, w421547, B.w798789]

section w196431

variable {Λ : B.T.Sub Unit} (h : v696127 B.T Λ)

theorem w125622 {Λ : B.T.Sub Unit} (t : Matrix κ' κ O) : B.iso κ' (((B.iso κ).symm (Λ.pow κ)).map t) ≤ Λ.pow κ' := by
  obtain ⟨U, rfl⟩ := (B.iso Unit).surjective Λ
  rw [← w349090 B (κ := κ), ← w349090 B (κ := κ'), OrderIso.symm_apply_apply, OrderIso.le_iff_le]
  exact v747052.Sub.w458927 t U

theorem w013531 : Monotone fun S : M.Sub κ => w747904 h (B.w199037 S) := fun S S' hle =>
  w081530 h (B.w087250 S).1.1 (B.w087250 S').1.1 (B.w199037.monotone hle)

def w452142 : M.Sub κ →o B.T.Sub κ := ⟨fun S => w747904 h (B.w199037 S), w013531 B h⟩

theorem w496789 (S : M.Sub κ) :
    (B.T.w340776 Λ h).v229830 (w452142 B h S) ∧ (B.T.w340776 Λ h).v857391 (w452142 B h S) = w322504.w553964 S := by
  obtain ⟨h1, h2⟩ := w886220 h (B.w087250 S).1
  exact ⟨h1, h2.trans (B.w087250 S).2⟩

theorem w269776 (S : M.Sub κ) (S' : M.Sub κ') :
    w452142 B h (S.w530411 S' : M.Sub (κ ⊕ κ')) = (w452142 B h S).w530411 (w452142 B h S') := by
  show w747904 h (B.w199037 (S.w530411 S')) = (w747904 h (B.w199037 S)).w530411 (w747904 h (B.w199037 S'))
  rw [B.w789482]
  exact w968775 h (B.w087250 S).1 (B.w087250 S').1

theorem w055548 (t : Matrix κ' κ O) (S : M.Sub κ) (S' : M.Sub κ') :
    w452142 B h (S ⊓ S'.v663963 (toF t)) = w452142 B h S ⊓ B.iso κ (((B.iso κ').symm (w452142 B h S')).v663963 t) := by
  show w747904 h (B.w199037 (S ⊓ S'.v663963 (toF t))) =
    w747904 h (B.w199037 S) ⊓ B.iso κ (((B.iso κ').symm (w747904 h (B.w199037 S'))).v663963 t)
  have hC := (B.w087250 S).1.1
  have hC' := (B.w087250 S').1.1
  have w437290 : Λ.pow κ ≤ B.iso κ (((B.iso κ').symm (Λ.pow κ')).v663963 t) := by
    rw [← OrderIso.symm_apply_le, ← v747052.Sub.w122697, OrderIso.le_symm_apply]
    exact w125622 B t
  simp only [w747904]
  rw [B.w373948, B.w049420 _ t _ hC _ hC']
  simp only [InfHomClass.map_inf, v747052.Sub.v584414]
  apply le_antisymm
  · exact le_inf (le_inf inf_le_left (inf_le_right.trans inf_le_left))
      (le_inf (inf_le_left.trans w437290) (inf_le_right.trans inf_le_right))
  · exact le_inf (inf_le_left.trans inf_le_left)
      (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right))

theorem w516328 (t : Matrix κ' κ O) (S : M.Sub κ) :
    B.iso κ' (((B.iso κ).symm (w452142 B h S)).map t) ≤ w452142 B h (S.map (toF t)) := by
  show B.iso κ' (((B.iso κ).symm (w747904 h (B.w199037 S))).map t) ≤ w747904 h (B.w199037 (S.map (toF t)))
  have hC := (B.w087250 S).1.1
  refine le_inf ?_ ?_
  · refine le_trans ((B.iso κ').monotone (v747052.Sub.v146988 t ((B.iso κ).symm.monotone inf_le_left))) ?_
    exact w125622 B t
  · refine le_trans ((B.iso κ').monotone (v747052.Sub.v146988 t ((B.iso κ).symm.monotone inf_le_right))) ?_
    rw [← B.w616575 _ t _ hC]
    exact (B.T.w369498 _ (B.w859572 t _ hC) (B.w087250 _).1.1).mpr (B.w536965 t S)

end w196431

def _root_.w883580.Field.v640539.w340776 (B : v640539 𝔽 O M P 𝔓) (Λ : B.T.Sub Unit) (h : v696127 B.T Λ) :
    v640539 𝔽 O M P 𝔓 :=
  { B with
    T := B.T.w340776 Λ h
    w878183 := fun t => w125622 B t
    w199037 := w452142 B h
    w087250 := w496789 B h
    w789482 := w269776 B h
    w373948 := w055548 B h
    w536965 := w516328 B h }

section Comp

variable (φ : M.tov747052.Hom M.tov747052) (hφ : w322504.w289513 φ)

theorem w589220 : Monotone fun S : M.Sub κ => B.w199037 (φ.app κ S) := fun _ _ hle =>
  B.w199037.monotone (OrderHomClass.mono (φ.app κ) hle)

def w008088 : M.Sub κ →o B.T.Sub κ := ⟨fun S => B.w199037 (φ.app κ S), w589220 B φ⟩

include hφ in
theorem w784627 (S : M.Sub κ) : B.T.v229830 (w008088 B φ S) ∧ B.T.v857391 (w008088 B φ S) = w322504.w553964 S :=
  ⟨(B.w087250 _).1, (B.w087250 _).2.trans (hφ κ S)⟩

theorem w235390 (S : M.Sub κ) (S' : M.Sub κ') :
    w008088 B φ (S.w530411 S' : M.Sub (κ ⊕ κ')) = (w008088 B φ S).w530411 (w008088 B φ S') := by
  show B.w199037 (φ.app _ (S.w530411 S')) = (B.w199037 (φ.app κ S)).w530411 (B.w199037 (φ.app κ' S'))
  rw [v747052.Hom.w077665]
  exact B.w789482 _ _

theorem w796865 (t : Matrix κ' κ O) (S : M.Sub κ) (S' : M.Sub κ') :
    w008088 B φ (S ⊓ S'.v663963 (toF t)) = w008088 B φ S ⊓ B.iso κ (((B.iso κ').symm (w008088 B φ S')).v663963 t) := by
  show B.w199037 (φ.app κ (S ⊓ S'.v663963 (toF t))) =
    B.w199037 (φ.app κ S) ⊓ B.iso κ (((B.iso κ').symm (B.w199037 (φ.app κ' S'))).v663963 t)
  rw [InfHomClass.map_inf, φ.w884161]
  exact B.w373948 t _ _

theorem w923314 (t : Matrix κ' κ O) (S : M.Sub κ) :
    B.iso κ' (((B.iso κ).symm (w008088 B φ S)).map t) ≤ w008088 B φ (S.map (toF t)) := by
  show B.iso κ' (((B.iso κ).symm (B.w199037 (φ.app κ S))).map t) ≤ B.w199037 (φ.app κ' (S.map (toF t)))
  rw [φ.w169061]
  exact B.w536965 t _

end Comp

def _root_.w883580.Field.v640539.comp (B : v640539 𝔽 O M P 𝔓) (φ : M.tov747052.Hom M.tov747052) (hφ : w322504.w289513 φ) :
    v640539 𝔽 O M P 𝔓 :=
  { B with
    w199037 := w008088 B φ
    w087250 := w784627 B φ hφ
    w789482 := w235390 B φ
    w373948 := w796865 B φ
    w536965 := w923314 B φ }

variable (φ : M.tov747052.Hom M.tov747052) (hφ : w322504.w289513 φ)

theorem w453351 (y : M.F) (hy : (Set.range y.step).Finite) :
    (B.comp φ hφ).v485645.w893878 y = B.v485645.w893878 (w322504.w842033 φ (fun A => hφ Unit A) y) := by
  have hs : (w322504.w842033 φ (fun A => hφ Unit A) y).step = φ.app Unit ∘ y.step :=
    funext fun a => w322504.w829031 _ _ y a
  have hy' : (Set.range (w322504.w842033 φ (fun A => hφ Unit A) y).step).Finite := by
    rw [hs, Set.range_comp]
    exact hy.image _
  have h1 := (B.comp φ hφ).v485645.w255624 y hy
  have h2 := B.v485645.w255624 _ hy'
  simp only [hs, Function.comp_apply] at h2
  exact v887503.ext (Subtype.ext (h1.unique h2))

theorem w242519 (y : M.F) :
    (B.comp φ hφ).v485645.w893878 y = B.v485645.w893878 (w322504.w842033 φ (fun A => hφ Unit A) y) := by
  have := Continuous.ext_on w560912.w905942 (B.comp φ hφ).v485645.w197083
    (B.v485645.w197083.comp (w080701.w673103 φ (fun A => hφ Unit A)).continuous)
    (fun y hy => w453351 B φ hφ y hy)
  exact congrFun this y

theorem w602009 (y : M.F) :
    w322504.w842033 φ (fun A => hφ Unit A) y.w219048 = (w322504.w842033 φ (fun A => hφ Unit A) y).w219048 := by
  apply w560912.w014939 dense_univ
  intro a _
  simp [w560912.w219048, w080701.w028751]

theorem w008130 (y : M.F) : (B.comp φ hφ).v485645.v885041 y = B.v485645.v885041 (w322504.w842033 φ (fun A => hφ Unit A) y) := by
  show (B.comp φ hφ).v485645.w893878 y.w219048 = B.v485645.w893878 (w322504.w842033 φ (fun A => hφ Unit A) y).w219048
  rw [w242519, w602009]

theorem w711558 (y : M.F) (n : B.T.tow738040.X) :
    (B.comp φ hφ).v485645.b y n = B.v485645.b (w322504.w842033 φ (fun A => hφ Unit A) y) n := by
  simp only [w877358.b, w008130, w322504.w919229]
  rfl

end w920300.w196431
