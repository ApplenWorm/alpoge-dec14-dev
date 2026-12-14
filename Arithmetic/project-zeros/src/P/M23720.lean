module

public import P.M58629
public import P.M51577
public import P.M58155
public import P.M61051
public import P.M11065
public import P.M34049
public import P.M94734
public import P.M00188
public import P.M65838
public import P.M89781

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400.w101317

open w883580 w357961 w357961.w080701 w903466 w920300.w502244 w920300.v477383

private theorem w940423 {A B : w131897 → Prop} (h : ∀ ω, A ω → B ω) : v780494 A ≤ v780494 B := by
  unfold v780494
  exact measureReal_mono (fun ω hω => h ω hω)

private theorem w891172 (A B : w131897 → Prop) : v780494 (fun ω => A ω ∨ B ω) ≤ v780494 A + v780494 B := by
  unfold v780494
  exact measureReal_union_le _ _

private theorem w906807 {τ : Type} [Fintype τ] [DecidableEq τ] {q : τ → ℕ} [∀ α, NeZero (q α)]
    {Z : w131897 → ∀ α, ZMod (q α)} (w512847 : w369767 Z) (α : τ) : w369767 fun o => Z o α := by
  have hb : v527728 (Pi.evalAddMonoidHom (fun β => ZMod (q β)) α) :=
    w904530 _ (fun y => ⟨Function.update 0 α y, by simp⟩)
  exact w512847.comp hb

private theorem w857180 {n : ℕ} [NeZero n] {P : ZMod n → Prop} (s : Finset ℕ)
    (h : ∀ y, P y → y.val ∈ s) : w932335.v780494 P ≤ (s.card : ℝ) / n := by
  classical
  unfold w932335.v780494
  rw [ZMod.card]
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  apply div_le_div_of_nonneg_right _ hn.le
  exact_mod_cast Finset.card_le_card_of_injOn (fun y : ZMod n => y.val)
    (fun y hy => h y (Finset.mem_filter.mp hy).2)
    (fun y _ z _ hyz => ZMod.val_injective n hyz)

private theorem w634441 {T M : ℝ} (hT : 100 ≤ T) (hM : T ≤ M) :
    w001460 (2 * (3 * (M ^ 4)⁻¹)) T ≤ M⁻¹ / 2 := by
  have w646646 : 0 < M := by linarith
  unfold w001460
  have r : (2 * (3 * (M ^ 4)⁻¹)) ^ ((3 : ℝ) / 4) ≤ 6 * (M ^ 3)⁻¹ := by
    rw [show 2 * (3 * (M ^ 4)⁻¹) = 6 * (M ^ 4)⁻¹ by ring, Real.mul_rpow (by norm_num) (by positivity)]
    have e1 : (6 : ℝ) ^ ((3 : ℝ) / 4) ≤ 6 := by
      calc (6 : ℝ) ^ ((3 : ℝ) / 4) ≤ 6 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 6 := Real.rpow_one 6
    have e2 : ((M ^ 4)⁻¹) ^ ((3 : ℝ) / 4) = (M ^ 3)⁻¹ := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast M 4, ← Real.rpow_mul w646646.le]
      norm_num
    rw [e2]; exact mul_le_mul_of_nonneg_right e1 (by positivity)
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have w694113 : 2 * (3 * (M ^ 4)⁻¹) * T ≤ 6 * (M ^ 3)⁻¹ := by
    have h1 : 2 * (3 * (M ^ 4)⁻¹) * T = 6 * (M ^ 3)⁻¹ * (T / M) := by field_simp; ring
    have h2 : T / M ≤ 1 := by rw [div_le_one w646646]; exact hM
    rw [h1]
    have h3 : 0 ≤ 6 * (M ^ 3)⁻¹ := by positivity
    nlinarith
  have w033666 : (M⁻¹ / 2) ^ 2 = (M ^ 3)⁻¹ * (M / 4) := by field_simp; ring
  rw [w033666]
  have h3 : 0 < (M ^ 3)⁻¹ := by positivity
  have h4 := mul_le_mul_of_nonneg_left (show (24 : ℝ) ≤ M / 4 by linarith) h3.le
  nlinarith

private theorem w587349 {σ : Type} [Fintype σ] [DecidableEq σ] (e : w561867 Unit Empty σ) {Q : σ → ℕ}
    (u : ℤ) (X : Box Q) : e.w381272 u X (e.lo ()) = X (e.lo ()) := by
  have w721173 : e.symm (e.lo ()) = Sum.inl ((), 1) := e.symm_apply_apply _
  simp [w561867.w381272, w561867.w013313, w721173]

private theorem w276707 {σ : Type} [Fintype σ] [DecidableEq σ] (e : w561867 Unit Empty σ) {Q : σ → ℕ}
    [∀ α, NeZero (Q α)] {u : ℤ} {H K : ℝ} (hK : 0 < K) (hu : (|u| : ℝ) ≤ H)
    (hQ : H * K * Q (e.lo ()) ≤ Q (e.up ())) {B : w131897 → Box Q} (hB : w369767 B) :
    v780494 (fun o => ((e.w381272 u (B o) (e.up ())).val : ℤ) ≠
      ((B o (e.up ())).val : ℤ) + u * ((B o (e.lo ())).val : ℤ)) ≤ K⁻¹ := by
  classical
  have w388665 : w369767 fun o => B o (e.up ()) := w906807 hB _
  have w396826 : (0 : ℝ) < Q (e.up ()) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hm : ((u.natAbs : ℕ) : ℝ) ≤ H := by rw [Nat.cast_natAbs]; exact_mod_cast hu
  have hfin : ((u.natAbs * Q (e.lo ()) : ℕ) : ℝ) / (Q (e.up ()) : ℕ) ≤ K⁻¹ := by
    push_cast
    have w137697 : (u.natAbs : ℝ) * Q (e.lo ()) * K ≤ Q (e.up ()) := by
      calc (u.natAbs : ℝ) * Q (e.lo ()) * K ≤ H * Q (e.lo ()) * K := by gcongr
        _ = H * K * Q (e.lo ()) := by ring
        _ ≤ Q (e.up ()) := hQ
    rw [div_le_iff₀ w396826]
    have := mul_le_mul_of_nonneg_right w137697 (inv_nonneg.mpr hK.le)
    rw [mul_assoc, mul_inv_cancel₀ hK.ne', mul_one] at this
    nlinarith
  rcases le_or_gt 0 u with h0 | h0
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have key : ∀ Z : Box Q, ¬ (Q (e.up ()) ≤ (Z (e.up ())).val + m * Q (e.lo ())) →
        ((e.w381272 (m : ℤ) Z (e.up ())).val : ℤ) = ((Z (e.up ())).val : ℤ) + (m : ℤ) * ((Z (e.lo ())).val : ℤ) := by
      intro Z w512847
      rw [not_le] at w512847
      have hxl : (Z (e.lo ())).val < Q (e.lo ()) := ZMod.val_lt _
      have w978027 : m * (Z (e.lo ())).val ≤ m * Q (e.lo ()) := Nat.mul_le_mul_left _ hxl.le
      have hlt : (Z (e.up ())).val + m * (Z (e.lo ())).val < Q (e.up ()) := by linarith
      rw [e.w449472]
      have hc : Z (e.up ()) + ((((m : ℤ) * ((Z (e.lo ())).val : ℤ) : ℤ)) : ZMod (Q (e.up ()))) =
          (((((Z (e.up ())).val + m * (Z (e.lo ())).val : ℕ) : ℤ)) : ZMod (Q (e.up ()))) := by
        push_cast; simp
      rw [hc, ZMod.val_intCast, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hlt)]
      push_cast; ring
    calc _ ≤ v780494 (fun o => Q (e.up ()) ≤ (B o (e.up ())).val + m * Q (e.lo ())) :=
          w940423 (fun o h => by by_contra h'; exact h (key _ h'))
      _ = w932335.v780494 (fun y : ZMod (Q (e.up ())) => Q (e.up ()) ≤ y.val + m * Q (e.lo ())) :=
          w063112.w134808 w388665 (fun y => Q (e.up ()) ≤ y.val + m * Q (e.lo ()))
      _ ≤ ((Finset.Ico (Q (e.up ()) - m * Q (e.lo ())) (Q (e.up ()))).card : ℝ) / (Q (e.up ()) : ℕ) :=
          w857180 _ (fun y hy => Finset.mem_Ico.mpr ⟨Nat.sub_le_iff_le_add.mpr hy, ZMod.val_lt y⟩)
      _ ≤ ((Int.natAbs (m : ℤ) * Q (e.lo ()) : ℕ) : ℝ) / (Q (e.up ()) : ℕ) := by
          rw [Nat.card_Ico, Int.natAbs_natCast]
          gcongr
          exact tsub_tsub_le
      _ ≤ K⁻¹ := hfin
  · obtain ⟨m, hm'⟩ : ∃ m : ℕ, u = -(m : ℤ) := ⟨u.natAbs, by omega⟩
    have key : ∀ Z : Box Q, ¬ ((Z (e.up ())).val < m * Q (e.lo ())) →
        ((e.w381272 u Z (e.up ())).val : ℤ) = ((Z (e.up ())).val : ℤ) + u * ((Z (e.lo ())).val : ℤ) := by
      intro Z w512847
      rw [not_lt] at w512847
      have hxl : (Z (e.lo ())).val < Q (e.lo ()) := ZMod.val_lt _
      have w978027 : m * (Z (e.lo ())).val ≤ m * Q (e.lo ()) := Nat.mul_le_mul_left _ hxl.le
      have w415551 : (Z (e.up ())).val < Q (e.up ()) := ZMod.val_lt _
      rw [e.w449472]
      have hc : Z (e.up ()) + (((u * ((Z (e.lo ())).val : ℤ) : ℤ)) : ZMod (Q (e.up ()))) =
          (((((Z (e.up ())).val : ℤ) + u * ((Z (e.lo ())).val : ℤ) : ℤ)) : ZMod (Q (e.up ()))) := by
        push_cast; simp
      have hlo : (0 : ℤ) ≤ ((Z (e.up ())).val : ℤ) + u * ((Z (e.lo ())).val : ℤ) := by
        rw [hm']
        have : ((m * (Z (e.lo ())).val : ℕ) : ℤ) ≤ ((Z (e.up ())).val : ℤ) := by exact_mod_cast w978027.trans w512847
        push_cast at this
        linarith
      have hhi : ((Z (e.up ())).val : ℤ) + u * ((Z (e.lo ())).val : ℤ) < (Q (e.up ()) : ℤ) := by
        rw [hm']
        have : (0 : ℤ) ≤ (m : ℤ) * ((Z (e.lo ())).val : ℤ) := by positivity
        have h2 : ((Z (e.up ())).val : ℤ) < (Q (e.up ()) : ℤ) := by exact_mod_cast w415551
        linarith
      rw [hc, ZMod.val_intCast, Int.emod_eq_of_lt hlo hhi]
    have w952903 : Int.natAbs u = m := by rw [hm']; simp
    calc _ ≤ v780494 (fun o => (B o (e.up ())).val < m * Q (e.lo ())) :=
          w940423 (fun o h => by by_contra h'; exact h (key _ h'))
      _ = w932335.v780494 (fun y : ZMod (Q (e.up ())) => y.val < m * Q (e.lo ())) :=
          w063112.w134808 w388665 (fun y => y.val < m * Q (e.lo ()))
      _ ≤ ((Finset.range (m * Q (e.lo ()))).card : ℝ) / (Q (e.up ()) : ℕ) :=
          w857180 _ (fun y hy => Finset.mem_range.mpr hy)
      _ ≤ ((Int.natAbs u * Q (e.lo ()) : ℕ) : ℝ) / (Q (e.up ()) : ℕ) := by
          rw [Finset.card_range, w952903]
      _ ≤ K⁻¹ := hfin

open Classical in
theorem w371930 (c₁ : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
    {w : w883580.w178017} {sc : w816080} (e : w561867 Unit Empty σ)
    {Q : σ → ℕ} [∀ α, NeZero (Q α)] {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.w514595 sc (Q α) (st α)) {u : ℤ} {H : ℝ},
    1 ≤ H → (|u| : ℝ) ≤ H → H * sc.T ^ c * Q (e.lo ()) ≤ Q (e.up ()) → sc.e ≤ (sc.T ^ c)⁻¹ →
    ∀ B : w131897 → Box Q, w369767 B →
      (∀ R₁ D₁ : ℝ, 2 * sc.G + 1 ≤ R₁ → 10 ^ 6 * ((c₁ : ℝ) + 3) * sc.G ^ 2 ≤ D₁ →
        w.v090508 ((w479061 e (fun α => (J α).tow223076.tow889322) u).Y B) R₁ D₁ (sc.T ^ c₁)⁻¹) ∧
      sc.ω.w953472 (sc.T ^ c₁)⁻¹ (fun P =>
        ∀ E : σ → w131897 → ZMod ((P : ℕ) ^ sc.n), w098394 sc.τ E (fun α => w136914 fun o => B o α) →
          dist (w.A.w420401 P ((w479061 e (fun α => (J α).tow223076.tow889322) u).Y B))
              (w.v439092 P sc.n (st (e.up ())) (fun ω => E (e.up ()) ω + ((u : ℤ) : ZMod ((P : ℕ) ^ sc.n)) *
                E (e.lo ()) ω) ⊞₂ w.v439092 P sc.n (st (e.lo ())) (E (e.lo ()))) ≤ (sc.T ^ c₁)⁻¹ ∧
            |(w.v439092 P sc.n (st (e.up ())) (fun ω => E (e.up ()) ω + ((u : ℤ) : ZMod ((P : ℕ) ^ sc.n)) *
                E (e.lo ()) ω) ⊞₂ w.v439092 P sc.n (st (e.lo ())) (E (e.lo ()))).v463997| ≤ (sc.T ^ c₁)⁻¹) := by
  refine ⟨4 * (c₁ + 2), ?_⟩
  intro c hc σ _ _ w sc e Q _ st J u H hH hu w328243 he B hB
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w404670 : 0 < sc.T := by linarith
  have w857782 : 1 ≤ sc.T := by linarith
  have w232560 : sc.T ≤ sc.G := sc.w935568; have he0 := sc.w126749
  set t : ℝ := (sc.T ^ c₁)⁻¹ with ht
  have w846707 : 0 < t := by positivity
  set M : ℝ := sc.T ^ (c₁ + 2) with w357003
  have hM1 : sc.T ≤ M := by rw [w357003]; exact le_self_pow₀ w857782 (by omega)
  have w646646 : 0 < M := by linarith
  have w236722 : M ^ 4 ≤ sc.T ^ c := by
    rw [w357003, ← pow_mul]; exact pow_le_pow_right₀ w857782 (by omega)
  have w056306 : 0 < sc.T ^ c := by positivity
  have w526117 : sc.e ≤ (M ^ 4)⁻¹ := he.trans (inv_anti₀ (by positivity) w236722)
  have w627551 : (M ^ 4)⁻¹ ≤ M⁻¹ / 100 := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    have h3 : 100 ≤ M ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) (hT.trans hM1) 3]
    have : M⁻¹ / 100 * M ^ 4 = M ^ 3 / 100 := by field_simp
    rw [this, le_div_iff₀ (by norm_num)]; linarith
  have w245137 : M⁻¹ ≤ t / 10000 := by
    have h2 : M = sc.T ^ c₁ * sc.T ^ 2 := by rw [w357003, pow_add]
    have h3 : 10000 ≤ sc.T ^ 2 := by nlinarith
    rw [h2, mul_inv, ht]
    have h4 : (sc.T ^ 2)⁻¹ ≤ 1 / 10000 := by rw [inv_le_comm₀ (by positivity) (by norm_num)]; simpa using h3
    nlinarith [(by positivity : 0 ≤ (sc.T ^ c₁)⁻¹)]
  have w580534 : 0 < M⁻¹ := by positivity
  have w020018 : sc.τ ≤ sc.e := by
    have h1 : sc.e / sc.T ≤ sc.e := div_le_self he0.le w857782
    have h2 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one w404670]; linarith [sc.w174030, (div_le_one w404670).mpr (show (1:ℝ) ≤ sc.T from w857782)]
    have h0 : 0 ≤ sc.e / sc.T := by positivity
    have h3 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T := pow_le_of_le_one h0 h2 (by norm_num)
    linarith [sc.w840497]
  set w247790 : w131897 → ZMod (Q (e.up ())) := fun o => e.w381272 u (B o) (e.up ()) with w349244
  set w117843 : w131897 → ZMod (Q (e.lo ())) := fun o => B o (e.lo ()) with w777211
  have hSU : w369767 fun o => e.w381272 u (B o) := v477383.w723595 (e.w259327 u) _ hB
  have w815779 : w369767 w247790 := w906807 hSU (e.up ())
  have w168011 : w369767 w117843 := w906807 hB (e.lo ())
  have hY : (w479061 e (fun α => (J α).tow223076.tow889322) u).Y B = (J (e.up ())).Y w247790 ⊞₂ (J (e.lo ())).Y w117843 := by
    have h : (fun o => e.w381272 u (B o) (e.lo ())) = w117843 := funext fun o => w587349 e u (B o)
    rw [← h]
    exact w658928.w691704 e _ _
  obtain ⟨yx, hyx, hdx⟩ := (J (e.up ())).approx w247790 w815779
  obtain ⟨w580876, w315725, hdy⟩ := (J (e.lo ())).approx w117843 w168011
  set S : ℝ := sc.G * M with w677583
  have w417284 : 1 ≤ sc.G := by linarith
  have w707638 : sc.G ≤ S := by rw [w677583]; nlinarith
  have w088852 : 100 ≤ S := by linarith
  have hS0 : 0 < S := by linarith
  have hΛ : S ^ 10 ≤ sc.ω.Λ := by
    have w090203 : sc.e * M ≤ 1 := by
      have := mul_le_mul_of_nonneg_right (w526117.trans (w627551.trans (by linarith)) : sc.e ≤ M⁻¹) w646646.le
      rwa [inv_mul_cancel₀ w646646.ne'] at this
    have h1 : S ≤ sc.G / sc.e := by
      rw [le_div_iff₀ he0, w677583]; nlinarith
    have w415612 : 1 ≤ sc.G / sc.e := w707638.trans (h1.trans le_rfl) |>.trans' w417284
    have h2 : S ^ 10 ≤ (sc.G / sc.e) ^ 10 := pow_le_pow_left₀ hS0.le h1 10
    have h3 : (sc.G / sc.e) ^ 10 ≤ (sc.G / sc.e) ^ 20 := pow_le_pow_right₀ w415612 (by norm_num)
    linarith [sc.w659948]
  have hδ1 : 1 / S ≤ 1 := by rw [div_le_one hS0]; linarith
  have hδ : 1 / S ≤ M⁻¹ / 100 := by
    rw [div_le_iff₀ hS0, w677583]
    have : M⁻¹ * M = 1 := inv_mul_cancel₀ w646646.ne'
    nlinarith
  obtain ⟨z, w484762, hz, w892596⟩ := w429240 w.w727006 sc.ω w088852 le_rfl hδ1 w707638 w707638 w707638 w707638 hΛ hyx w315725
  have w441784 : dist z ((J (e.up ())).Y w247790 ⊞₂ (J (e.lo ())).Y w117843) ≤ sc.e + sc.e + 1 / S := by
    calc dist z ((J (e.up ())).Y w247790 ⊞₂ (J (e.lo ())).Y w117843) ≤
          dist z (yx ⊞₂ w580876) + dist (yx ⊞₂ w580876) ((J (e.up ())).Y w247790 ⊞₂ (J (e.lo ())).Y w117843) := dist_triangle _ _ _
      _ ≤ 1 / S + (dist yx ((J (e.up ())).Y w247790) + dist w580876 ((J (e.lo ())).Y w117843)) :=
          add_le_add hz (w933315 _ _ _ _)
      _ ≤ sc.e + sc.e + 1 / S := by linarith
  refine ⟨fun R₁ D₁ hR₁ w731726 => ?_, ?_⟩
  · rw [hY]
    refine ⟨z, w484762.mono ?_ ?_, ?_⟩
    · linarith
    · have w817782 : Real.log sc.G ≤ sc.G := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have w154330 : Real.log sc.T ≤ sc.G := (Real.log_le_sub_one_of_pos w404670).trans (by linarith)
      have w702144 : Real.log S ≤ ((c₁ : ℝ) + 3) * sc.G := by
        rw [w677583, Real.log_mul (by linarith) w646646.ne', w357003, Real.log_pow]
        push_cast
        have h1 : ((c₁ : ℝ) + 2) * Real.log sc.T ≤ ((c₁ : ℝ) + 2) * sc.G :=
          mul_le_mul_of_nonneg_left w154330 (by positivity)
        linarith
      have w308160 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
      have hc3 : (0 : ℝ) ≤ (c₁ : ℝ) + 3 := by positivity
      have w456038 : 10 ^ 4 * (sc.G + sc.G + 1) * Real.log S ≤ 10 ^ 4 * (3 * sc.G) * (((c₁ : ℝ) + 3) * sc.G) := by
        apply mul_le_mul _ w702144 w308160 (by positivity)
        linarith
      have w475049 : sc.G + sc.G ≤ ((c₁ : ℝ) + 3) * sc.G ^ 2 := by
        have h1 : sc.G ≤ sc.G ^ 2 := by nlinarith
        have h2 : 3 * sc.G ^ 2 ≤ ((c₁ : ℝ) + 3) * sc.G ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith [hc3, (Nat.cast_nonneg c₁ : (0 : ℝ) ≤ c₁)]) (by positivity)
        linarith
      have w303567 : 10 ^ 4 * (3 * sc.G) * (((c₁ : ℝ) + 3) * sc.G) = 3 * 10 ^ 4 * (((c₁ : ℝ) + 3) * sc.G ^ 2) := by ring
      have w824431 : 10 ^ 6 * ((c₁ : ℝ) + 3) * sc.G ^ 2 = 10 ^ 6 * (((c₁ : ℝ) + 3) * sc.G ^ 2) := by ring
      have w353047 : 0 ≤ ((c₁ : ℝ) + 3) * sc.G ^ 2 := by positivity
      linarith
    · linarith
  ·
    set τ' : ℝ := 3 * (M ^ 4)⁻¹ with w119154
    have hττ' : sc.τ ≤ τ' := by
      rw [w119154]
      have : 0 ≤ (M ^ 4)⁻¹ := by positivity
      linarith
    have w440303 : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hτ2 : 2 * τ' ≤ 1 := by rw [w119154]; linarith
    have hP0 : ∀ P ∈ sc.ω.S, (0 : ℝ) < ((P : ℕ) : ℝ) := fun P _ => by exact_mod_cast P.prop.pos
    have w768970 : ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := fun P hP =>
      pow_le_pow_left₀ (hP0 P hP).le (sc.w694196 P hP).2 _
    have hq : ∀ (Q : ℕ) [NeZero Q], 10 * sc.Y ^ sc.n ≤ sc.τ * Q →
        ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n / Q ≤ sc.τ := by
      intro Q _ hQ P hP
      rw [div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q))]
      linarith [w768970 P hP, pow_nonneg (hP0 P hP).le sc.n]
    have hh : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ sc.T := by
      intro P hP
      have h1 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (hP0 P hP) (sc.w694196 P hP).2
      exact (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans sc.w746105
    obtain ⟨w898623, w149917⟩ := w178017.w223076.w124723 w (J (e.up ())).tow223076 (J (e.up ())).w321324 (J (e.up ())).le_one
      hττ' hτ2 (hq _ (J (e.up ())).hat) hh
    obtain ⟨w226225, w055339⟩ := w178017.w223076.w124723 w (J (e.lo ())).tow223076 (J (e.lo ())).w321324 (J (e.lo ())).le_one
      hττ' hτ2 (hq _ (J (e.lo ())).hat) hh
    have w070485 := w898623.names w247790 w815779
    have w238911 := w226225.names w117843 w168011
    rw [w149917] at w070485
    rw [w055339] at w238911
    have hk := w634441 hT hM1
    have w264725 := v052466.w953472.v873474 sc.ω (v052466.w953472.v873474 sc.ω w070485 w238911) w892596
    refine v052466.w953472.mono sc.ω w264725 (by linarith) ?_
    rintro P - ⟨⟨hx, hy⟩, w922698, -⟩ E ⟨w904687, w455779⟩
    have : Fact (P : ℕ).Prime := ⟨P.2⟩
    set w774165 : w131897 → ZMod ((P : ℕ) ^ sc.n) := fun ω => E (e.up ()) ω + ((u : ℤ) : ZMod ((P : ℕ) ^ sc.n)) *
      E (e.lo ()) ω with w848964
    have w713276 : e.up () ≠ e.lo () := fun h => by simpa using e.injective h
    have w699041 : w369767 w774165 := by
      let f : (σ → ZMod ((P : ℕ) ^ sc.n)) →+ ZMod ((P : ℕ) ^ sc.n) :=
        { toFun := fun X => X (e.up ()) + ((u : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * X (e.lo ())
          map_zero' := by simp
          map_add' := fun X X' => by simp only [Pi.add_apply]; ring }
      have hf : v527728 f := w904530 f (fun y => ⟨Function.update 0 (e.up ()) y, by simp [f, Function.update_of_ne w713276.symm]⟩)
      exact w904687.comp hf
    have w044716 : w369767 (E (e.lo ())) := w906807 w904687 (e.lo ())
    have w788700 : v780494 (fun o => w774165 o ≠ w398963 _ (w136914 w247790) o) ≤ τ' := by
      calc v780494 (fun o => w774165 o ≠ w398963 _ (w136914 w247790) o) ≤
            v780494 (fun o => (E (e.up ()) o ≠ w398963 _ (w136914 fun o => B o (e.up ())) o ∨
              E (e.lo ()) o ≠ w398963 _ (w136914 fun o => B o (e.lo ())) o) ∨
              ((e.w381272 u (B o) (e.up ())).val : ℤ) ≠
                ((B o (e.up ())).val : ℤ) + u * ((B o (e.lo ())).val : ℤ)) := by
            refine w940423 fun o h => ?_
            by_contra hn
            simp only [not_or, not_not] at hn
            obtain ⟨⟨h1, h2⟩, h3⟩ := hn
            apply h
            simp only [w848964, w349244, w398963, w136914] at h1 h2 ⊢
            rw [h1, h2, h3]
            push_cast
            ring
        _ ≤ (sc.τ + sc.τ) + (sc.T ^ c)⁻¹ :=
            (w891172 _ _).trans (add_le_add ((w891172 _ _).trans (add_le_add (w455779 _) (w455779 _)))
              (w276707 e w056306 hu w328243 hB))
        _ ≤ τ' := by
            have : (sc.T ^ c)⁻¹ ≤ (M ^ 4)⁻¹ := inv_anti₀ (by positivity) w236722
            rw [w119154]; linarith
    have hxE := hx w774165 ⟨w699041, w788700⟩
    have w726112 := hy (E (e.lo ())) ⟨w044716, (w455779 (e.lo ())).trans hττ'⟩
    have d1 : dist (w.A.w420401 P ((J (e.up ())).Y w247790 ⊞₂ (J (e.lo ())).Y w117843)) (w.A.w420401 P z) ≤
        sc.e + sc.e + 1 / S := by
      refine (w.w429674 P _ _).trans ?_
      rw [dist_comm]; exact w441784
    have d3 : dist (w.A.w420401 P yx ⊞₂ w.A.w420401 P w580876)
        (w.A.w420401 P ((J (e.up ())).Y w247790) ⊞₂ w.A.w420401 P ((J (e.lo ())).Y w117843)) ≤ sc.e + sc.e :=
      (w933315 _ _ _ _).trans (add_le_add ((w.w429674 P _ _).trans hdx) ((w.w429674 P _ _).trans hdy))
    have w485701 : dist (w.A.w420401 P ((J (e.up ())).Y w247790) ⊞₂ w.A.w420401 P ((J (e.lo ())).Y w117843))
        (w.v439092 P sc.n (st (e.up ())) w774165 ⊞₂ w.v439092 P sc.n (st (e.lo ())) (E (e.lo ()))) ≤
        (sc.e + 4 * w001460 (2 * τ') sc.T) + (sc.e + 4 * w001460 (2 * τ') sc.T) :=
      (w933315 _ _ _ _).trans (add_le_add hxE w726112)
    have d := dist_triangle4 (w.A.w420401 P ((J (e.up ())).Y w247790 ⊞₂ (J (e.lo ())).Y w117843)) (w.A.w420401 P z)
      (w.A.w420401 P yx ⊞₂ w.A.w420401 P w580876) (w.v439092 P sc.n (st (e.up ())) w774165 ⊞₂ w.v439092 P sc.n (st (e.lo ())) (E (e.lo ())))
    have w032385 := dist_triangle (w.A.w420401 P yx ⊞₂ w.A.w420401 P w580876)
      (w.A.w420401 P ((J (e.up ())).Y w247790) ⊞₂ w.A.w420401 P ((J (e.lo ())).Y w117843))
      (w.v439092 P sc.n (st (e.up ())) w774165 ⊞₂ w.v439092 P sc.n (st (e.lo ())) (E (e.lo ())))
    have w648381 : w001460 (2 * τ') sc.T ≤ M⁻¹ / 2 := by rw [w119154]; exact hk
    have hdist : dist (w.A.w420401 P ((J (e.up ())).Y w247790 ⊞₂ (J (e.lo ())).Y w117843))
        (w.v439092 P sc.n (st (e.up ())) w774165 ⊞₂ w.v439092 P sc.n (st (e.lo ())) (E (e.lo ()))) ≤ t := by
      linarith
    rw [hY]
    refine ⟨hdist, ?_⟩
    have w141339 : v296260 ((w.A.res P).M.Sub Unit) = 1 := w357961.w080701.v155653.w136977 (w.A.res P)
    have hm := w357961.w560912.w869930 w141339 (w.A.w420401 P ((J (e.up ())).Y w247790 ⊞₂ (J (e.lo ())).Y w117843))
      (w.v439092 P sc.n (st (e.up ())) w774165 ⊞₂ w.v439092 P sc.n (st (e.lo ())) (E (e.lo ())))
    rw [(w194888 P _).1, w357961.w560912.w115079, (J (e.up ())).mean w247790 w815779, (J (e.lo ())).mean w117843 w168011, add_zero,
      zero_sub, abs_neg] at hm
    exact hm.trans hdist

end w920300.v307400.w101317
