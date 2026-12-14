import P.M76645
import P.M44436

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open w399838.X
set_option autoImplicit false
noncomputable section
namespace w581521.w608183
open Matrix
section w453070
variable {n : ℕ} {L : w148367 n} {K : Type} [Field K] [CharZero K]
section str
variable {X Y : w427199 n K} {u0 u1 w780697 : w295602 n K}
end str
section w881442
variable {x E F : w295602 n K} (w512847 : w873665 L 2 x) (hE : E ∈ wt L x 2) (hF : F ∈ wt L x (-2))
  (hEF : ad L K E *ᵥ F = x)
end w881442
end w453070
theorem w370600 [w399838.T.Sc] (w217802 : w581521.w608183.T.w643235) : w581521.w608183.T.w700140 := by
  intro c
  obtain ⟨C, hC⟩ := w217802 c
  refine ⟨0, fun _ _ => ⟨0, ?_⟩⟩
  intro n L l _inst a β B δ w t d hB
  obtain ⟨w690464, -, hex⟩ := hC n L ℚ_[l] (w972854 l) (l ^ β) d.ok.1
  have ty := d.ty.1
  obtain ⟨-, w238992, w392273, hEF, -⟩ := ty.two hB
  obtain ⟨-, hZ2, -, w515585, w023467⟩ := ty.w084346
  have hl : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  obtain ⟨μ, w795119⟩ : ∃ μ : ℚ_[l], μ = (l : ℚ_[l]) ^ a := ⟨_, rfl⟩
  have hμ : μ ≠ 0 := by rw [w795119]; exact pow_ne_zero _ hl
  have w209888 := w625902 hZ2 w238992
  have w931733 := w855918 hZ2 w392273
  have w269027 : ∀ c : ℚ_[l], ∃ g : GL (Fin n) ℚ_[l], g.1 = w116444 (ad L ℚ_[l] d.E) c ∧ w213904 L (c • d.E) g := fun c => by
    have hn : IsNilpotent (ad L ℚ_[l] (c • d.E)) := ⟨3, by rw [w581521.L.w758509, smul_pow, w209888, smul_zero]⟩
    obtain ⟨g, hg, -⟩ := hex _ hn
    exact ⟨g, by rw [hg.2, w581521.L.w758509, w497814 w209888], hg⟩
  have w983202 : ∀ c : ℚ_[l], ∃ g : GL (Fin n) ℚ_[l], g.1 = w116444 (ad L ℚ_[l] d.F) c ∧ w213904 L (c • d.F) g := fun c => by
    have hn : IsNilpotent (ad L ℚ_[l] (c • d.F)) := ⟨3, by rw [w581521.L.w758509, smul_pow, w931733, smul_zero]⟩
    obtain ⟨g, hg, -⟩ := hex _ hn
    exact ⟨g, by rw [hg.2, w581521.L.w758509, w497814 w931733], hg⟩
  choose w495287 w201905 using w269027
  choose w428499 w168782 using w983202
  have w694725 : ∀ c, (w495287 c).1 = w116444 (ad L ℚ_[l] d.E) c := fun c => (w201905 c).1
  have w704305 : ∀ c, (w428499 c).1 = w116444 (ad L ℚ_[l] d.F) c := fun c => (w168782 c).1
  have w597002 : ∀ c, w495287 c ∈ w896646 L ℚ_[l] := fun c => Subgroup.subset_closure ⟨_, (w201905 c).2⟩
  have mF : ∀ c, w428499 c ∈ w896646 L ℚ_[l] := fun c => Subgroup.subset_closure ⟨_, (w168782 c).2⟩
  have hT : d.t₀ = w495287 μ * w428499 (-μ⁻¹) * w495287 μ * w495287 (-1) * w428499 1 * w495287 (-1) := by
    refine Units.ext ?_
    simp only [Units.val_mul, w694725, w704305]
    refine w508520 hZ2 fun i hi y hy => ?_
    rw [d.tt.2.2 i y hy]
    change _ = w662155 (ad L _ d.E) (ad L _ d.F) μ *ᵥ y
    rw [w800578 hZ2 w238992 w392273 hEF hμ hi hy, w795119, ← _root_.zpow_natCast, ← _root_.zpow_mul]
  have w770321 : t ∈ w896646 L ℚ_[l] := by
    rw [d.tt.2.1 hB, hT]
    exact mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (w597002 _) (mF _)) (w597002 _)) (w597002 _)) (mF _)) (w597002 _)
  obtain ⟨s, hs⟩ : ∃ s, s = w495287 1 * w428499 (-1) * w495287 1 := ⟨_, rfl⟩
  have hsG : s ∈ G L ℚ_[l] := w690464 (by rw [hs]; exact mul_mem (mul_mem (w597002 _) (mF _)) (w597002 _))
  have w202965 : s.1 = w116444 (ad L ℚ_[l] d.E) 1 * w116444 (ad L ℚ_[l] d.F) (-1) * w116444 (ad L ℚ_[l] d.E) 1 := by
    rw [hs]; simp only [Units.val_mul, w694725, w704305]
  have w495200 : ad L ℚ_[l] d.E *ᵥ d.x = -((2 : ℚ_[l]) • d.E) := by
    rw [w581521.L.w605519, w188363.1 w238992]; norm_num
  have hXE : ad L ℚ_[l] d.E *ᵥ d.E = 0 := w581521.L.w567354 _
  have w108896 : ad L ℚ_[l] d.F *ᵥ d.x = (2 : ℚ_[l]) • d.F := by
    rw [w581521.L.w605519, w188363.1 w392273]; norm_num
  have hYE : ad L ℚ_[l] d.F *ᵥ d.E = -d.x := by rw [w581521.L.w605519, hEF]
  have w929447 : ad L ℚ_[l] d.F *ᵥ d.F = 0 := w581521.L.w567354 _
  have hsx : s.1 *ᵥ d.x = -d.x := by
    have s1 : w116444 (ad L ℚ_[l] d.E) 1 *ᵥ d.x = d.x - (2 : ℚ_[l]) • d.E := by
      rw [w750434]; simp only [w495200, hXE, mulVec_neg, mulVec_smul, smul_zero, neg_zero]; module
    have s2 : w116444 (ad L ℚ_[l] d.F) (-1) *ᵥ (d.x - (2 : ℚ_[l]) • d.E) = -d.x - (2 : ℚ_[l]) • d.E := by
      rw [w750434]; simp only [mulVec_sub, mulVec_add, mulVec_neg, mulVec_smul, w108896, hYE, w929447, smul_zero]; module
    have w624511 : w116444 (ad L ℚ_[l] d.E) 1 *ᵥ (-d.x - (2 : ℚ_[l]) • d.E) = -d.x := by
      rw [w750434]; simp only [mulVec_sub, mulVec_neg, mulVec_smul, w495200, hXE, smul_zero, neg_zero, sub_zero]; module
    rw [w202965, ← mulVec_mulVec, ← mulVec_mulVec, s1, s2, w624511]
  have hHs : w581521.L.w954675 L s.1 := hsG.1.1
  have w221939 : ∀ {i : ℤ} {y : w295602 n ℚ_[l]}, y ∈ wt L d.x i → s.1 *ᵥ y ∈ wt L d.x (-i) := fun {i y} hy => by
    have e := congrArg (· *ᵥ y) (hHs d.x)
    simp only [← mulVec_mulVec, hsx, w581521.L.w846479, neg_mulVec, w188363.1 hy, mulVec_smul] at e
    rw [w188363, Int.cast_neg, neg_smul, e, neg_neg]
  have w393951 : ad L ℚ_[l] d.E *ᵥ d.h = 0 := by rw [w581521.L.w605519, w188363.1 w515585]; simp
  have w450578 : ad L ℚ_[l] d.F *ᵥ d.h = 0 := by rw [w581521.L.w605519, w188363.1 w023467]; simp
  have w800729 : s.1 *ᵥ d.h = d.h := by
    rw [w202965, ← mulVec_mulVec, ← mulVec_mulVec, w245162 w393951, w245162 w450578, w245162 w393951]
  have w597125 : s ∈ v817048 d.h := ⟨w800729, by
    change (s⁻¹).1 *ᵥ d.h = d.h
    conv_lhs => rw [← w800729]
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec]⟩
  have w893964 : d.e₁ *ᵥ d.E = d.E := by
    rw [← ty.mem.2.1, mulVec_mulVec, d.cut.2.2.1]
  have w249255 : d.e₁ *ᵥ d.F = d.F := by
    rw [← ty.mem.2.2.1, mulVec_mulVec, d.cut.2.2.1]
  have hXe : ad L ℚ_[l] d.E * (1 - d.e₁) = 0 := by
    rw [mul_sub, mul_one, w146740 d.cut.1 w893964, sub_self]
  have w356727 : ad L ℚ_[l] d.F * (1 - d.e₁) = 0 := by
    rw [mul_sub, mul_one, w146740 d.cut.1 w249255, sub_self]
  have w210690 : s.1 * (1 - d.e₁) = 1 - d.e₁ := by
    rw [w202965, mul_assoc, mul_assoc, w910389 hXe, w910389 w356727, w910389 hXe]
  have hsδ : s ∈ v888293 {δ.1} := (d.ww.2.2 s hsG).1 w210690 w597125
  have w169195 : w581521.L.w954675 L w.1 := d.ww.1.1.1
  have w105981 : w.1 *ᵥ d.E = d.E := by rw [← ty.mem.2.1, mulVec_mulVec, d.ww.2.1]
  have w631577 : w.1 *ᵥ d.F = d.F := by rw [← ty.mem.2.2.1, mulVec_mulVec, d.ww.2.1]
  have w167091 : Commute w.1 (ad L ℚ_[l] d.E) := by
    show w.1 * ad L ℚ_[l] d.E = ad L ℚ_[l] d.E * w.1
    rw [w169195 d.E, w105981]
  have w381114 : Commute w.1 (ad L ℚ_[l] d.F) := by
    show w.1 * ad L ℚ_[l] d.F = ad L ℚ_[l] d.F * w.1
    rw [w169195 d.F, w631577]
  have hws : Commute w.1 s.1 := by
    rw [w202965]; exact ((w938899 w167091 1).mul_right (w938899 w381114 (-1))).mul_right (w938899 w167091 1)
  have w157203 : s ∈ v888293 {δ.1, w.1} := by
    obtain ⟨h1, h2⟩ := hsδ
    have w860464 : (s : w427199 n ℚ_[l]) ∈ Submonoid.centralizer {δ.1} := h1
    have h2' : ((s⁻¹ : GL (Fin n) ℚ_[l]) : w427199 n ℚ_[l]) ∈ Submonoid.centralizer {δ.1} := h2
    refine ⟨show (s : w427199 n ℚ_[l]) ∈ Submonoid.centralizer {δ.1, w.1} from
      Submonoid.mem_centralizer_iff.2 fun g hg => ?_,
      show ((s⁻¹ : GL (Fin n) ℚ_[l]) : w427199 n ℚ_[l]) ∈ Submonoid.centralizer {δ.1, w.1} from
      Submonoid.mem_centralizer_iff.2 fun g hg => ?_⟩
    · rcases hg with rfl | rfl
      · exact Submonoid.mem_centralizer_iff.1 w860464 _ (Set.mem_singleton _)
      · exact hws.eq
    · rcases hg with rfl | rfl
      · exact Submonoid.mem_centralizer_iff.1 h2' _ (Set.mem_singleton _)
      · exact hws.units_inv_right.eq
  refine ⟨w770321, s, ⟨hsG, w157203⟩, ?_⟩
  rw [d.tt.2.1 hB, mul_inv_eq_iff_eq_mul, eq_inv_mul_iff_mul_eq]
  refine Units.ext ?_
  simp only [Units.val_mul]
  refine w508520 hZ2 fun i _ y hy => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, d.tt.2.2 i y hy, mulVec_smul, mulVec_smul, d.tt.2.2 (-i) _ (w221939 hy),
    smul_smul, ← _root_.zpow_add₀ hl, show (a : ℤ) * i + a * -i = 0 by ring, _root_.zpow_zero, one_smul]
end w581521.w608183
