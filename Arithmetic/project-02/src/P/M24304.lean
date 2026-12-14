import P.M76460
import P.M51342

noncomputable section

namespace w439130.w893729.v024315

namespace w813894

open Module w902588 w657597
open scoped NNReal Classical

variable {L Ω K W : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K]
  [AddCommGroup W] [Module K W]

theorem w499937 (V : ValuationSubring K) (G : Finset W) (f : W →ₗ[K] K) {a : V.ValueGroup}
    (h : ∀ g ∈ G, V.valuation (f g) ≤ a) {w : W} (hw : w ∈ w502884 G V) : V.valuation (f w) ≤ a := by
  induction hw using Submodule.span_induction with
  | mem y hy => exact h y hy
  | zero => simp
  | add y z _ _ hy hz => rw [map_add]; exact (V.valuation.map_add _ _).trans (max_le hy hz)
  | smul c y _ hy =>
    have : c • y = (c : K) • y := rfl
    rw [this, map_smul, smul_eq_mul, map_mul]
    exact (mul_le_of_le_one_left' (V.valuation_le_one c)).trans hy

theorem w086051 {r : ℕ} {j : Fin (r + 2)} (hj : (Fin.last r).castSucc < j) : j = Fin.last (r + 1) := by
  have := j.isLt
  rw [Fin.lt_def, Fin.val_castSucc, Fin.val_last] at hj
  exact Fin.ext (by rw [Fin.val_last]; omega)

def v015178 {r : ℕ} (e : Basis (Fin (r + 2)) K W) (g : W) : W →ₗ[K] K :=
  e.repr g (Fin.last r).castSucc • e.coord (Fin.last (r + 1)) -
    e.repr g (Fin.last (r + 1)) • e.coord (Fin.last r).castSucc

theorem w114068 {r : ℕ} (e : Basis (Fin (r + 2)) K W) (g h : W) :
    v015178 e g h = e.repr g (Fin.last r).castSucc * e.repr h (Fin.last (r + 1)) -
      e.repr g (Fin.last (r + 1)) * e.repr h (Fin.last r).castSucc := by
  simp [v015178]

variable [IsAlgClosed K] {r : ℕ} {G : Finset W} {e : Basis (Fin (r + 2)) K W} {M : Fin (r + 2) → v445937 K}

theorem w253649 (hS : w175802 L Ω G e M) {V : ValuationSubring K} (hV : Over L Ω V) :
    (∀ g ∈ G, V.valuation (e.repr g (Fin.last _)) ≤ v115716 (M (Fin.last _)) V) ∧
      ∃ g ∈ G, V.valuation (e.repr g (Fin.last _)) = v115716 (M (Fin.last _)) V := by
  obtain ⟨u, hu⟩ := w211147 (M (Fin.last _)) V
  have hu0 := w113527 hu
  rw [← w023851.mp hu]
  have hle : ∀ g ∈ G, V.valuation (e.repr g (Fin.last _)) ≤ V.valuation u := fun g hg =>
    (v759039 V hu0).2 (hS.2 V hV _ u _ hu ⟨g, Submodule.subset_span hg,
      fun j hj => absurd hj (not_lt.2 (Fin.le_last j)), rfl⟩)
  refine ⟨hle, ?_⟩
  obtain ⟨w, hw, -, hwu⟩ := hS.1 V hV _ u hu
  rcases G.eq_empty_or_nonempty with rfl | w713276
  · exfalso
    have : w = 0 := by simpa [w502884] using hw
    exact hu0 (by simp [← hwu, this])
  obtain ⟨g, hg, hmax⟩ := G.exists_max_image (fun g => V.valuation (e.repr g (Fin.last _))) w713276
  refine ⟨g, hg, le_antisymm (hle g hg) ?_⟩
  have := w499937 V G (e.coord (Fin.last _)) (a := V.valuation (e.repr g (Fin.last _)))
    (fun g' hg' => by simpa using hmax g' hg') hw
  simpa [hwu] using this

theorem w709537 (hS : w175802 L Ω G e M) {V : ValuationSubring K} (hV : Over L Ω V) :
    (∀ w ∈ w502884 G V, e.repr w (Fin.last _) = 0 →
      V.valuation (e.repr w (Fin.last r).castSucc) ≤ v115716 (M (Fin.last r).castSucc) V) ∧
    ∃ w ∈ w502884 G V, e.repr w (Fin.last _) = 0 ∧
      V.valuation (e.repr w (Fin.last r).castSucc) = v115716 (M (Fin.last r).castSucc) V := by
  obtain ⟨u, hu⟩ := w211147 (M (Fin.last r).castSucc) V
  rw [← w023851.mp hu]
  obtain ⟨w, hw, hz, hwu⟩ := hS.1 V hV _ u hu
  refine ⟨fun w' hw' h0 => (v759039 V (w113527 hu)).2 (hS.2 V hV _ u _ hu ⟨w', hw', fun j hj => ?_, rfl⟩),
    w, hw, hz _ (Fin.castSucc_lt_last _), by rw [hwu]⟩
  rw [w086051 hj]
  exact h0

theorem w344026 (hS : w175802 L Ω G e M) {V : ValuationSubring K} (hV : Over L Ω V) :
    (∀ g ∈ G, ∀ h ∈ G, V.valuation (v015178 e g h) ≤
      v115716 (M (Fin.last _)) V * v115716 (M (Fin.last r).castSucc) V) ∧
    ∃ g ∈ G, ∃ h ∈ G, V.valuation (v015178 e g h) =
      v115716 (M (Fin.last _)) V * v115716 (M (Fin.last r).castSucc) V := by
  obtain ⟨hle, g₁, hg₁, h₁⟩ := w253649 hS hV
  obtain ⟨hle', w₀, hw₀, hl₀, h₀⟩ := w709537 hS hV
  set a := e.repr g₁ (Fin.last (r + 1)) with w112074
  have ha : a ≠ 0 := fun h => w781220 (M _) V (by rw [← h₁, h, map_zero])
  have red : ∀ g ∈ G, ∃ α ∈ V, V.valuation (e.repr g (Fin.last r).castSucc -
      α * e.repr g₁ (Fin.last r).castSucc) ≤ v115716 (M (Fin.last r).castSucc) V ∧
      e.repr g (Fin.last (r + 1)) = α * a := by
    intro g hg
    have hα : e.repr g (Fin.last (r + 1)) / a ∈ V := (v759039 V ha).1 (h₁ ▸ hle g hg)
    refine ⟨_, hα, ?_, by field_simp⟩
    have hmem : g - (e.repr g (Fin.last (r + 1)) / a) • g₁ ∈ w502884 G V :=
      Submodule.sub_mem _ (Submodule.subset_span hg) (w738408 hα (Submodule.subset_span hg₁))
    have h0 : e.repr (g - (e.repr g (Fin.last (r + 1)) / a) • g₁) (Fin.last _) = 0 := by
      simp only [map_sub, map_smul, Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, ← w112074]
      field_simp
      ring
    simpa using hle' _ hmem h0
  have key : ∀ γ ∈ V, ∀ y : K, V.valuation y ≤ v115716 (M (Fin.last r).castSucc) V →
      V.valuation (γ * a * y) ≤ v115716 (M (Fin.last _)) V * v115716 (M (Fin.last r).castSucc) V := by
    intro γ hγ y hy
    rw [map_mul, map_mul, mul_assoc, h₁]
    exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 hγ)).trans (mul_le_mul' le_rfl hy)
  have w974735 : ∀ g ∈ G, ∀ h ∈ G, V.valuation (v015178 e g h) ≤
      v115716 (M (Fin.last _)) V * v115716 (M (Fin.last r).castSucc) V := by
    intro g hg h hh
    obtain ⟨α, hα, hg', hgl⟩ := red g hg
    obtain ⟨β, hβ, hh', w950397⟩ := red h hh
    have e1 : v015178 e g h = β * a * (e.repr g (Fin.last r).castSucc - α * e.repr g₁ (Fin.last r).castSucc) -
        α * a * (e.repr h (Fin.last r).castSucc - β * e.repr g₁ (Fin.last r).castSucc) := by
      rw [w114068, hgl, w950397]; ring
    rw [e1]
    exact (V.valuation.map_sub _ _).trans (max_le (key β hβ _ hg') (key α hα _ hh'))
  refine ⟨w974735, g₁, hg₁, ?_⟩
  have hw : V.valuation (v015178 e g₁ w₀) = v115716 (M (Fin.last _)) V * v115716 (M (Fin.last r).castSucc) V := by
    rw [w114068, hl₀, mul_zero, zero_sub, Valuation.map_neg, map_mul, ← w112074, h₁, h₀]
  obtain ⟨h, hh, hmax⟩ := G.exists_mem_eq_sup ⟨g₁, hg₁⟩ fun h => V.valuation (v015178 e g₁ h)
  refine ⟨h, hh, le_antisymm (w974735 g₁ hg₁ h hh) ?_⟩
  rw [← hw, ← hmax]
  exact w499937 V G (v015178 e g₁) (fun h' hh' => Finset.le_sup (f := fun h => V.valuation (v015178 e g₁ h)) hh') hw₀

omit [IsAlgClosed K] in
theorem w487523 [IsAlgClosed K] {t : Ω} {x : K} {B : v445937 K →ₗ[ℚ] v445937 K →ₗ[ℚ] ℝ} (hB : w706670 L t x B)
    {ι : Type} [Fintype ι] (s : ι → K) (D : v445937 K) (h : ∀ V : ValuationSubring K, Over L Ω V →
      (∀ i, V.valuation (s i) ≤ v115716 D V) ∧ ∃ i, V.valuation (s i) = v115716 D V) :
    w081366 L Ω B D := by
  have hs : s ≠ 0 := by
    rintro rfl
    obtain ⟨i, hi⟩ := (h ⊤ fun _ => ValuationSubring.mem_top _).2
    exact w781220 D ⊤ (by rw [← hi]; simp)
  have w789555 : w694117 L Ω D (v500975 s) := fun V hV => by
    rw [w546479 hs]
    obtain ⟨hle, i, hi⟩ := h V hV
    exact le_antisymm (hi.symm.le.trans (Finset.le_sup (f := fun i => V.valuation (s i)) (Finset.mem_univ i)))
      (Finset.sup_le fun j _ => hle j)
  obtain ⟨S, -, hS⟩ := w890947 hs
  intro E hE
  rw [hB.symm, w789555.v957874.right hB E, hS, hB.symm]
  exact hB.w301740 S E hE

end w813894

theorem w209307 : w897440 := by
  intro _ _ _ L Ω K _ _ _ _ _ t x _ hx B hB W _ _ r G e M hS
  have := hx.closed
  refine ⟨w813894.w487523 hB (fun g : G => e.repr g.1 (Fin.last _)) _ fun V hV => ?_,
    w813894.w487523 hB (fun p : G × G => w813894.v015178 e p.1.1 p.2.1) _ fun V hV => ?_⟩
  · obtain ⟨hle, g, hg, h⟩ := w813894.w253649 hS hV
    exact ⟨fun i => hle i.1 i.2, ⟨g, hg⟩, h⟩
  · obtain ⟨hle, g, hg, h, hh, e1⟩ := w813894.w344026 hS hV
    rw [w657597.w962835]
    exact ⟨fun p => hle p.1.1 p.1.2 p.2.1 p.2.2, (⟨g, hg⟩, ⟨h, hh⟩), e1⟩

end w439130.w893729.v024315
