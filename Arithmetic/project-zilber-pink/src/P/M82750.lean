import P.M44676
import P.M44436

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open w399838.X
set_option autoImplicit false
noncomputable section
namespace w581521.w608183.w508236
open Matrix NumberField w753068
open L (w954675 w178655 w605519 w758509 w550753 w512220 w963047 w611040 w198395 w003932)
open E (w870640)
open w926680 (w871141 w770535)
open W (w039537)
section
variable {n m : ℕ} {L : w148367 n} {L₁ : w148367 m} {T : Submodule ℂ (w295602 n ℂ)} (R : w288919 L T) {e ε π : w427199 n ℂ}
  {J : Matrix (Fin m) (Fin n) ℂ} {J' : Matrix (Fin n) (Fin m) ℂ} (p : w275744 L L₁ J J' ε) {Y : w295602 m ℂ} {u : w295602 n ℂ}
include p
end
variable {D D' : w063846} {i : w231743 D D'} {c q c₁ C C' q₁ : ℕ} {s : w329807 i c q} {τ : w445784 s} (κ : w886229 τ c₁ C C' q₁)
theorem w597917 [w399838.T.Sc] (w883369 : w581521.w608183.T.w792789) (w209878 : w424224) (w075365 : w210422) (w770129 : w374916) : w581521.w608183.T.w250134 := by
  intro c c₁
  refine (w883369 c₁).v817128 fun C₀ h C C' hC => (h C hC).elim fun E sp => ⟨2 * E + 3 + 2, ?_⟩
  intro D D' i q s τ q₁ κ q₂ a y y' tr e w110838 pa w942729
  replace sp := fun l m k h => (sp _ _ _ _ _ _ _ _ _ (κ.d l m) k h).2
  clear h
  have := v460242 s
  have : NumberField ↥(s.L ⊔ s.L' ⊔ i.F) := {}
  have p := w254877 κ.b s.w451517.1.fa.2.2.1
  have q0 := κ.b.w910061.2.1
  have w959806 : w871141 (ad κ.D₁.L ℚ y') = ad κ.D₁.L ℂ (v337716 (w729349 y')) := w600122 (Rat.castHom ℂ) y'
  have w370372 : IsNilpotent (ad κ.D₁.L ℂ (v337716 (w729349 y'))) := w959806 ▸ w110838.map (Rat.castHom ℂ).mapMatrix
  have ce := w105234 s.R' p (w337609 s w770129) w370372 (w959806 ▸ pa)
  have sY : ∀ σ : ℂ ≃+* ℂ, σ ∘ (κ.b.J' *ᵥ v337716 (w729349 y')) = κ.b.J'.map σ *ᵥ v337716 (w729349 y') := fun σ =>
    (w828134 σ _ (v337716 (w729349 y'))).trans (congrArg _ (funext fun k => map_ratCast σ (y' k)))
  have ar := fun (σ : ℂ ≃+* ℂ) k => v447657 s.R' (p.map σ) (r := w729349 y') (x := κ.x')
    (connectedComponentIn_subset _ _ (κ.b.w910061.2.2.1.2.2.2.1 _ s.w022064.2.1.pt.1.1)) (by
      rw [w886229.x', w039537, L.w801708, show Matrix.map _ Complex.ofReal = (w622489 ℂ κ.b.ι).map σ from Matrix.ext fun x y => by simp [w622489],
        mulVec_mulVec, ← w471523, w828903 p κ.b.w403562.2.2.2.1]
      exact w607510 s.R' (p.map σ).e (L.w101330.2 fun φ =>
        L.w990276.1 s.w022064.2.1.pt.1.2.2 (φ ∘ₗ Complex.ofRealAm.toLinearMap.restrictScalars ℚ)))
    (v382633 s κ.b.rat.1 σ) (v382633 s κ.b.rat.2.1 σ) k (s.w022064.2.1.pr k).2.2.2.2.1
  have w173738 : ∀ (l : w682678) (σ : ℂ ≃+* ℂ) j, (τ.v l).ν (w596062 D.L (s.R'.π j) (κ.b.J'.map σ *ᵥ v337716 (w729349 y'))) ≤
      ((τ.v l).ν q₁)⁻¹ ^ 3 * (((τ.v l).ν q₁)⁻¹ ^ E * ((τ.v l).ν q₂)⁻¹) ^ 2 := fun l σ j => by
    have o : ∀ N : ℕ, 0 < N → 1 ≤ ((τ.v l).ν N)⁻¹ := fun N h => by rw [w421579.w045500 _ h]; exact one_le_pow₀ (v596482 l)
    have w761905 : v080436 (w972854 l) 1 (Rat.castHom ℚ_[l] ∘ w684624 y) := fun k => (congrArg norm (Rat.cast_intCast _)).trans_le (Padic.norm_int_le_one _)
    have w445233 : Rat.castHom ℚ_[l] ∘ y' = (w733344 l a).1 *ᵥ (Rat.castHom ℚ_[l] ∘ w684624 y) := e ▸ w828134 _ _ _
    rw [show v337716 (w729349 y') = (τ.v l).κ ∘ Rat.castHom ℚ_[l] ∘ y' from funext fun k => (map_ratCast (τ.v l).κ (y' k)).symm] at ce ⊢
    by_cases m : l ∈ τ.𝓛
    · obtain ⟨k, w117922, kK⟩ := (tr.2.2 l).2 m
      rw [(κ.on l m).2.1] at kK
      refine w538968 κ w075365 m (by positivity) ce (fun z => w502688 (sp l m k ((κ.on l m).2.2.1 ▸ w117922) _ z ?_) ?_) σ j
      · rw [w445233, mulVec_mulVec]; exact one_mul (1 : ℝ) ▸ w779333.v821038 kK.1.2.1.1 w761905 one_pos.le one_pos.le
      · rw [pow_mul', ← w421579.w045500 (τ.v l) q0]; exact le_mul_of_one_le_right (by positivity) (o _ tr.2.1)
    · refine w236842 κ w075365 _ (by positivity) (fun k => ((τ.v l).nm _).trans_le ?_) σ j
      rw [w445233]
      refine (w779333.v821038 ((tr.2.2 l).1 m).1 w761905 (by positivity) one_pos.le k).trans ?_
      rw [mul_one, ← w378530 (τ.v l)]; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (o _ q0))
  have z : ∀ j, s.R'.π j *ᵥ κ.b.J' *ᵥ v337716 (w729349 y') = 0 := fun j => (ar (.refl ℂ) j).2 (by_contra fun o => by
    have w532672 : ∀ k, (κ.b.J' *ᵥ v337716 (w729349 y')) k ∈ s.L ⊔ s.L' ⊔ i.F :=
      v308409 (fun a b => le_sup_right (a := s.L ⊔ s.L') (κ.b.rat.2.1 a b)) fun k => SubfieldClass.ratCast_mem _ (y' k)
    let η : ↥(s.L ⊔ s.L' ⊔ i.F) := ⟨q₁ ^ (2 * E + 3) * q₂ ^ 2 * w596062 D.L (s.R'.π j) (κ.b.J' *ᵥ v337716 (w729349 y')),
      mul_mem (mul_mem (pow_mem (natCast_mem _ _) _) (pow_mem (natCast_mem _ _) _)) (sum_mem (t := Finset.univ) fun k _ => mul_mem (w532672 k)
        (v308409 (A := w825663 D.L ℂ) (fun _ _ => intCast_mem _ _) (v308409 (fun a b => (le_sup_right.trans le_sup_left : s.L' ≤ s.L ⊔ s.L' ⊔ i.F)
          ((s.w022064.2.1.pr j).2.2.1 a b)) w532672) k))⟩
    have f : ∀ φ : ↥(s.L ⊔ s.L' ⊔ i.F) →+* ℂ, ∃ (σ : ℂ ≃+* ℂ) (k : _),
        φ η = q₁ ^ (2 * E + 3) * q₂ ^ 2 * w596062 D.L (s.R'.π k) (κ.b.J'.map σ *ᵥ v337716 (w729349 y')) := fun φ => by
      obtain ⟨σ, h⟩ := w209888.w119390.w800825 (algebraMap _ ℂ) φ
      obtain ⟨k, hk⟩ := (s.w022064.2.1.pr j).2.2.2.2.2 σ
      exact ⟨σ, k, (h η).symm.trans ((map_mul σ _ _).trans (by
        rw [w725462, hk, sY, map_mul, map_pow, map_pow, map_natCast, map_natCast]))⟩
    have n0 : 0 ≤ w770535 κ.D₁ κ.x' (w729349 y') := (norm_nonneg _).trans (ar (.refl ℂ) j).1
    have n1 : ∀ N : ℕ, 0 < N → (N : ℂ) ≠ 0 := fun N h => Nat.cast_ne_zero.2 h.ne'
    have := w209878 _ η 1 _ (fun h => mul_ne_zero (mul_ne_zero (pow_ne_zero _ (n1 _ q0)) (pow_ne_zero _ (n1 _ tr.2.1))) o
      (congrArg Subtype.val h)) one_ne_zero (fun φ => show _ ≤ ((q₁ : ℝ) + q₂) ^ (2 * E + 3 + 2) * w770535 κ.D₁ κ.x' (w729349 y') by
        obtain ⟨σ, k, h⟩ := f φ
        rw [h, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast, Complex.norm_natCast, pow_add _ (2 * E + 3)]
        exact mul_le_mul (by gcongr <;> simp) (ar σ k).1 (norm_nonneg _) (by positivity)) fun l _ => ⟨τ.v ⟨l, Fact.out⟩, by
        rw [Rat.cast_one, norm_one]
        refine Finset.prod_le_one₀ (fun φ _ => AbsoluteValue.nonneg _ _) fun φ _ => ?_
        obtain ⟨σ, k, h⟩ := f φ
        have a1 := (τ.v ⟨l, Fact.out⟩).ν.pos (n1 _ q0)
        have a2 := (τ.v ⟨l, Fact.out⟩).ν.pos (n1 _ tr.2.1)
        rw [h, map_mul, map_mul, map_pow, map_pow]
        exact (mul_le_mul_of_nonneg_left (w173738 ⟨l, Fact.out⟩ σ k) (by positivity)).trans_eq (by simp only [inv_pow]; field_simp; ring)⟩
    rw [Rat.cast_one, abs_one] at this
    exact (pow_lt_one₀ (by positivity) w942729 Module.finrank_pos.ne').not_ge this)
  have t := v509008 s.R' _ (s.R'.dec _).1 fun k h => (h (z k)).elim
  have u : κ.b.J' *ᵥ v337716 (w729349 y') = 0 := L.w128633 D.mem (w325698 s.R' (fun b w => by rw [zero_mulVec, (s.R'.w648953 _ t).1 b w]) fun k => by
    rw [zero_mulVec, ((s.R'.w648953 _ t).2 k).1, nil' p w370372 (s.R'.w314679 k).1 ((s.R'.w648953 _ t).2 k).1, zero_smul])
  have : y' = 0 := funext fun k => Rat.cast_eq_zero.1 (Complex.ofReal_eq_zero.1
    (congrFun (w534536 κ.b fun σ => by rw [← sY, u, w421579.v098781]) k))
  have : w684624 y = 0 := by rw [← one_mulVec (w684624 y), ← a.inv_mul, ← mulVec_mulVec, ← e, this, mulVec_zero]
  exact funext fun k => Int.cast_eq_zero.1 (congrFun this k)
end w581521.w608183.w508236
