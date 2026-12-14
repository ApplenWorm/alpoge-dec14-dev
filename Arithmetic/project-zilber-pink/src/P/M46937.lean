import P.M25065
import P.M97553

set_option autoImplicit false
noncomputable section
namespace w581521.w418758
open Matrix Complex w810138 w810138.w994896
open w810138.w645496 (w870640 w276988 w514288 w458269 w258983)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ} (k : w870640) (τ : w300491 g) {N N' : ℕ}

def w414082 (N : ℕ) : Set (v460876 g ℤ) := {w | ∃ σ v, (∀ a ∈ k, σ a = a) ∧ w180751 σ τ τ v ∧ w217070 3 (v 3) 1 ∧ w = v N}
def w363707 (N : ℕ) : Subring (v460876 g ℤ) := ((Subring.closure (w414082 k τ N)).map (w687699 N)).comap (w687699 N)
variable {k τ}
theorem w892994 {x y : v460876 g ℤ} (h : w687699 N x = w687699 N y) (m : y ∈ w363707 k τ N) : x ∈ w363707 k τ N := by
  rw [w363707, Subring.mem_comap] at m ⊢; rwa [h]
theorem w318744 {σ : ℂ ≃+* ℂ} {v : ℕ → v460876 g ℤ} (s : ∀ a ∈ k, σ a = a) (h : w180751 σ τ τ v) (h3 : w217070 3 (v 3) 1)
    (h0 : 0 < N') (d : N ∣ N') : v N' ∈ w363707 k τ N :=
  ⟨v N, Subring.subset_closure ⟨σ, v, s, h, h3, rfl⟩, w545402.1 (h.w555095 N N' h0 d)⟩
theorem w184468 (h0 : 0 < N') (d : N ∣ N') : w363707 k τ N' ≤ w363707 k τ N := by
  rintro x ⟨y, m, e⟩
  refine w892994 (w545402.1 ((w545402.2 e.symm).v873494 d)) (Subring.closure_le.2 ?_ m)
  rintro _ ⟨σ, v, s, h, h3, rfl⟩
  exact w318744 s h h3 h0 d
theorem w079185 (l1 : v804937) {σ : ℂ ≃+* ℂ} {v : ℕ → v460876 g ℤ} (s : ∀ a ∈ k, σ a = a) (h : w180751 σ τ τ v)
    (h3 : w217070 3 (v 3) 1) (h0 : 0 < N) : J (Fin g) ℤ * (v N)ᵀ * -J (Fin g) ℤ ∈ w363707 k τ N := by
  obtain ⟨w, a, b⟩ := (w353593.1 h).2.2.v308409 (w335355 l1 h.tgt)
  obtain ⟨c, -, hc⟩ := h.mul N h0
  refine w892994 ?_ (zsmul_mem (w318744 (σ := σ.symm) (fun x m => σ.symm_apply_eq.2 (s x m).symm)
    (w353593.2 ⟨h.tgt, h.src, a⟩) (w545402.2 (by simpa [w545402.1 h3] using (b 3 three_pos).1)) h0 dvd_rfl) c)
  have e : c • w N = -J (Fin g) ℤ * (c • J (Fin g) ℤ) * w N := by
    rw [mul_smul_comm, neg_mul, J_squared, neg_neg, smul_mul_assoc, one_mul]
  rw [e, map_mul _ _ (w N), map_mul _ (-_), ← w545402.1 hc]
  simp only [map_mul, map_neg, mul_assoc, (b N h0).2, mul_one, mul_neg, neg_mul]
theorem w500873 (l1 : v804937) (w079641 : v972529) (h : τ ∈ w499241 g) {x : v460876 g ℤ} (m : x ∈ w363707 k τ N) :
    ∃ B ∈ AddSubgroup.closure (w414082 k τ N), w217070 N x B := by
  obtain ⟨y, m, e⟩ := m
  let S : Submonoid (v460876 g ℤ) :=
    { carrier := w414082 k τ N
      one_mem' := ⟨.refl ℂ, fun _ => 1, fun _ _ => rfl, by
        have := (w149037 l1 w079641 g).2 1 τ h (.inl fun i j => by simp)
        rwa [(w079641 g).1, show v886128 (1 : w467740 g).1 = 1 from w005516, ((w079641 g).2.2.1 τ).1] at this, w545402.2 rfl, rfl⟩
      mul_mem' := by
        rintro _ _ ⟨σ, v, s, a, b, rfl⟩ ⟨σ', v', s', a', b', rfl⟩
        exact ⟨_, _, fun x m => by rw [RingEquiv.trans_apply, s' x m, s x m], (w149037 l1 w079641 g).1 _ _ _ _ _ _ _ a' a,
          w545402.2 (by rw [map_mul, w545402.1 b, w545402.1 b', ← map_mul, mul_one]), rfl⟩ }
  have := Subring.mem_closure_iff.1 m
  rw [show Submonoid.closure (w414082 k τ N) = S from S.closure_eq] at this
  exact ⟨y, this, w545402.2 e.symm⟩

theorem v791119 (l1 : v804937) (w079641 : v972529) (w285968 : w129794) (w924829 : w311857) (w599009 : w997614) (a1 : w496287) {X : ℕ} {𝔩 : Lie g} {k' : w870640}
    (w219224 : k ≤ k') (H : ∀ (τ : w300491 (w997872 g)) (𝔩 : Lie (w997872 g)), (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k', σ a = a) → w339653 σ τ) → v970510 𝔩 τ → 𝔩 ≤ w810138.v804134 τ →
      ∃ N ≤ X, v699124 (𝔩 : Set (v460876 (w997872 g) ℚ)) N)
    (o : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k', σ a = a) → ∃ v, w180751 σ τ τ v ∧ w217070 3 (v 3) 1)
    (t : v970510 𝔩 τ) (m : 𝔩 ≤ w810138.v804134 τ) (h0 : 0 < N) :
    ∃ b, 0 < b ∧ b ≤ X ∧ ∀ A, v886128 A ∈ 𝔩 → b • A ∈ w363707 k τ N := by
  obtain ⟨α, a0, a2, a3, w560602⟩ := w346712 (w363707 k τ N) h0 fun x => w892994 (w545402.1 (w343131.2 ⟨x, (zero_add _).symm⟩)) (zero_mem _)
  obtain ⟨t1, t2⟩ := w032704 (f670928 g) w285968 (fun i => (i, .inl 0)) t
  obtain ⟨c1, c2, w915672⟩ := w599009 _ α a0
  obtain ⟨w431854, w391106⟩ := c1 (𝔩.map (w444354 (f670928 g)))
  have u := SymplecticGroup.symplectic_det a0
  have back : ∀ Y ∈ w431854, ∃ Y₀ ∈ 𝔩, α * v231836 (w221971 (f670928 g)) ℚ Y₀ * α⁻¹ = Y := fun Y y => by
    have e : α * (α⁻¹ * Y * α) * α⁻¹ = Y := by
      rw [← mul_assoc, mul_nonsing_inv_cancel_left _ _ u, mul_nonsing_inv_cancel_right _ _ u]
    obtain ⟨Y₀, w253539, w223984⟩ := (w391106 _).2 (e ▸ y)
    exact ⟨Y₀, w253539, by rw [← e, ← w223984]; rfl⟩
  obtain ⟨b, w747348, w277002, w583709⟩ := H (w913766 α (v231836 (f670928 g) ℂ τ)) w431854 (fun σ s => by
      obtain ⟨v, w573381, h3⟩ := o σ s
      replace s := fun a m => s a (w219224 m)
      refine v939934 l1 w079641 a1 (w368214 (f670928 g) l1 w573381) a0 h0 fun N' p d => ?_
      rw [w224466]
      exact a2 _ (w318744 s w573381 h3 p d) (w184468 p d (w079185 l1 s w573381 h3 p)))
    (((w915672 _ _ w391106).2.2 _ t1.1.1).2.1 t1) fun Y y => by
      obtain ⟨Y₀, w253539, rfl⟩ := back Y y
      exact ((c2 _ t1.1.1).1 _).1 (t2 m ⟨Y₀, w253539, rfl⟩)
  refine ⟨b, w277002, w747348, fun A hA => ?_⟩
  obtain ⟨A', e⟩ := w560602 A
  obtain ⟨B, p, q⟩ := w583709 A'
  obtain ⟨Y₀, w253539, w223984⟩ := back _ p
  obtain ⟨w, w247127, rfl⟩ := a3 Y₀ (w223984 ▸ w108499 B)
  have : b • A = Fintype.card (w646443 g) • w := by
    refine w342742 ?_
    rw [w331641, w331641]
    refine sub_eq_zero.1 (w458269 w924829 t.1 _ (sub_mem (𝔩.smul_mem _ hA) (𝔩.smul_mem _ w253539)) fun Y y => ?_)
    have := q _ ((w391106 _).1 ⟨Y, y, rfl⟩)
    change ((_ - _) * (α * v231836 (w221971 (f670928 g)) ℚ Y * α⁻¹)).trace = 0 at this
    rw [sub_mul, trace_sub, smul_mul_assoc, trace_smul, e, ← w223984, ← mul_assoc, trace_mul_comm _ α⁻¹, mul_assoc _ α⁻¹,
      nonsing_inv_mul_cancel_left _ _ u, mul_assoc α, nonsing_inv_mul_cancel_left _ _ u, ← map_mul, w662057] at this
    rw [sub_mul, trace_sub, smul_mul_assoc, smul_mul_assoc, trace_smul, trace_smul]
    exact this
  rw [this]; exact nsmul_mem w247127 _

theorem w561160 (l1 : v804937) (w079641 : v972529) (w285968 : w129794) (w924829 : w311857) (w497427 : w973823) (w485162 : w814132) (w811016 : w753698) (w599009 : w997614) (w001567 : w660895)
    (base : w810138.w006228) (a1 : w496287) (w673710 : w810138.w650551) (w271599 : w514288) (c2 : w230523.w817818) (f1 : w230523.w459039) (g : ℕ) :
    ∃ c : ℕ, ∀ (k : w870640) (τ : w300491 g) (𝔩 : Lie g),
    (FiniteDimensional ℚ k ∧ ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ∃ v, w180751 σ τ τ v) → v970510 𝔩 τ → 𝔩 ≤ w810138.v804134 τ →
      ∃ b : ℕ, b ≤ (Module.finrank ℚ k + 2) ^ c ∧ v699124 (𝔩 : Set (v460876 g ℚ)) b ∧ ∀ A, v886128 A ∈ 𝔩 → ∀ N, 0 < N →
        ∃ B ∈ AddSubgroup.closure (w414082 k τ N), w217070 N (b • A) B := by
  have w748634 := w810138.w645496.T.w748634 w079641 w271599 f1
  obtain ⟨c, d1⟩ := den w285968 w497427 w485162 w811016 w001567 base w748634 w673710 g
  obtain ⟨e, d2⟩ := den w285968 w497427 w485162 w811016 w001567 base w748634 w673710 (w997872 g)
  obtain ⟨C, d3⟩ := w322376 l1 w079641 base a1 w271599 c2 f1 g
  obtain ⟨c', hc⟩ := v024928 ((Polynomial.C C * Polynomial.X + 2) ^ e)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_ofNat] at hc
  refine ⟨c' + c, fun k τ 𝔩 ⟨f, o⟩ t m => ?_⟩
  have sf : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → w339653 σ τ := fun σ s => by
    obtain ⟨v, w573381⟩ := o σ s
    exact ⟨τ, v, 1, w573381, by rw [(w079641 g).1, show v886128 (1 : w467740 g).1 = 1 from w005516, ((w079641 g).2.2.1 τ).1]⟩
  obtain ⟨n, n1, n0, w570428⟩ := d1 k τ 𝔩 f sf t m
  obtain ⟨k', w456038, w475049, w303567, o'⟩ := d3 k τ {τ} f fun σ s => by simpa only [Finset.mem_singleton, w339653] using sf σ s
  rw [Finset.card_singleton, mul_one] at w303567
  obtain ⟨b, w277002, w747348, w583709⟩ : ∃ b, 0 < b ∧ b ≤ (Module.finrank ℚ k + 2) ^ c' ∧
      ∀ N, 0 < N → ∀ A, v886128 A ∈ 𝔩 → b • A ∈ w363707 k τ N := by
    by_contra! hn
    choose! F w042989 A hA hF using hn
    have p : 0 < ∏ b ∈ Finset.Icc 1 ((Module.finrank ℚ k + 2) ^ c'), F b :=
      Finset.prod_pos fun b h => w042989 b (Finset.mem_Icc.1 h).1 (Finset.mem_Icc.1 h).2
    obtain ⟨b, w277002, w747348, w583709⟩ := v791119 l1 w079641 w285968 w924829 w599009 a1 w456038 (fun τ 𝔩 => d2 k' τ 𝔩 w475049) o' t m p
    replace w747348 := w747348.trans ((Nat.pow_le_pow_left (Nat.add_le_add_right w303567 2) e).trans (hc _))
    exact hF b w277002 w747348 (w184468 p (Finset.dvd_prod_of_mem _ (Finset.mem_Icc.2 ⟨w277002, w747348⟩)) (w583709 _ (hA b w277002 w747348)))
  refine ⟨b * n, by rw [pow_add]; exact Nat.mul_le_mul w747348 n1, ⟨by positivity, fun A => ?_⟩, fun A a N h0 =>
    w500873 l1 w079641 t.1.1 ?_⟩
  · obtain ⟨B, p, q⟩ := w570428 (b • A)
    refine ⟨B, p, fun Y y => ?_⟩
    rw [← q Y y, show v886128 (b • A) = _ from w331641 b A, smul_smul, Nat.cast_mul, mul_comm (b : ℚ)]; rfl
  · rw [mul_comm, mul_smul]; exact nsmul_mem (w583709 N h0 A a) _

end w581521.w418758
