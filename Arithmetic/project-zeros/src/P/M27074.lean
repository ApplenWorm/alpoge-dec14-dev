module

public import P.M58629
public import P.M85243
public import P.M24752
public import P.M52190
public import P.M93821
public import P.M82874
public import P.M77446
public import P.M81307
public import P.M23720
public import P.M70164
public import P.M51909
public import P.M63565
public import P.M01095
public import P.M30268
public import P.M30327

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400.w113893

open w883580 w357961 w357961.w080701 w903466 w920300.w502244 w920300.v307400

private theorem w629339 (w : w883580.w178017) (e : w561867 Unit Empty (Fin 2)) (P : Nat.Primes) (n : ℕ)
    (st : Fin 2 → ℕ → ℝ → ℝ≥0) (s : ℕ → ℝ → ℝ≥0) (hst : ∀ α, w849085 n (st α)) (hs : w849085 n s)
    (hle : ∀ α j μ, st α j μ ≤ s j μ) (u : ℤ) (E : Fin 2 → w131897 → ZMod ((P : ℕ) ^ n))
    (hE : w369767 fun ω α => E α ω) {Γ : Type} (V : w131897 → Γ) (hV : Loc V) :
    w530770 (w.v439092 P n (st (e.up ())) (fun ω => E (e.up ()) ω + ((u : ℤ) : ZMod ((P : ℕ) ^ n)) * E (e.lo ()) ω) ⊞₂
             w.v439092 P n (st (e.lo ())) (E (e.lo ()))) (w851296 (w.A.res P) V) ≤
      w530770 (w381257 Finset.univ fun α => w.v439092 P n s (E α)) (w851296 (w.A.res P) V) := by
  have w713276 : e.up () ≠ e.lo () := by
    intro h
    have := e.injective h
    simp at this
  have huniv : (Finset.univ : Finset (Fin 2)) = {e.up (), e.lo ()} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    obtain ⟨y, rfl⟩ := e.surjective x
    rcases y with ⟨⟨⟩, i⟩ | y
    · fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    · exact y.elim
  by_cases h7 : 7 ≤ (P : ℕ)
  · simp only [w883580.w178017.v439092, h7, ↓reduceDIte]
    rw [← w357961.w080701.Core.w046540, ← w883580.Core.w544622, ← w357961.w080701.Core.w740514 (w.core P) hV,
      ((w.core P).w870966 _ _).1, ((w.core P).w870966 _ _).1]
    have key := w920300.v476208.w506749 (w.sys P h7) (n := n) hst hs hle
      (Matrix.transvection (e.up ()) (e.lo ()) u)
      (by rw [Matrix.det_transvection_of_ne _ _ w713276]; simp) hE hV
    refine le_of_eq_of_le ?_ key
    congr 1
    simp only [w883580.Cone.v896483]
    rw [huniv, w357961.w080701.w352282.w853008 w713276]
    congr 2
    · funext ω
      simp only [Matrix.mulVec, dotProduct, Matrix.transvection, Matrix.map_apply, Matrix.add_apply,
        Matrix.one_apply, Matrix.single_apply, Fin.sum_univ_two]
      generalize e.up () = a at w713276 ⊢
      generalize e.lo () = b at w713276 ⊢
      fin_cases a <;> fin_cases b <;> simp at w713276 ⊢ <;> ring
    · funext ω
      simp only [Matrix.mulVec, dotProduct, Matrix.transvection, Matrix.map_apply, Matrix.add_apply,
        Matrix.one_apply, Matrix.single_apply, Fin.sum_univ_two]
      generalize e.up () = a at w713276 ⊢
      generalize e.lo () = b at w713276 ⊢
      fin_cases a <;> fin_cases b <;> simp at w713276 ⊢
  · simp only [w883580.w178017.v439092, h7, ↓reduceDIte]
    rw [huniv, w357961.w080701.w352282.w853008 w713276]

private theorem w067030 (g : w566519) {m n : ℕ} (hm : m ≤ n) (l L : ℕ) :
    w849085 n (w567058.w314290 g m l L) := by
  have hI : MeasurableSet (⋃ i ∈ Finset.Ico l (l + L), g.w158275 i) :=
    Finset.measurableSet_biUnion _ fun i _ => measurableSet_Ioc
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold w567058.w314290 w883580.v108763
    split_ifs
    · exact measurable_const.indicator hI
    · exact measurable_const
  · unfold w567058.w314290 w883580.v108763
    split_ifs
    · exact Set.indicator_apply_le' (fun _ => le_rfl) (fun _ => zero_le_one)
    · simp
  · unfold w567058.w314290 w883580.v108763
    by_cases h : j + 1 < m
    · simp only [h, (by omega : j < m), ↓reduceIte]
      exact le_rfl
    · simp only [h, ↓reduceIte]
      exact zero_le
  · have hjm : ¬ j < m := by omega
    unfold w567058.w314290    w883580.v108763
    simp [hjm]

private theorem w094182 {c : ℕ} {sc : w816080} {g : w566519} {Pl w776805 σ : Type} [Fintype σ]
    {e : w561867 Pl w776805 σ} {st : σ → ℕ → ℝ → ℝ≥0} {m l L q₀ : ℕ} {N Q : σ → ℕ} {H : ℝ}
    (hC : w780015 c sc g e st m l L q₀ N Q H) (α : σ) (j : ℕ) (μ : ℝ) :
    st α j μ ≤ w567058.w314290 g m l L j μ := by
  by_cases h0 : st α j μ = 0
  · rw [h0]
    exact zero_le
  obtain ⟨i, hi, hμ⟩ := hC.supp α j μ h0
  have hj : j < m := by
    by_contra hj
    exact h0 (by rw [(hC.w321324 α).2.2.2 j (by omega)]; rfl)
  unfold w567058.w314290 w883580.v108763
  have hmem : μ ∈ ⋃ i ∈ Finset.Ico l (l + L), g.w158275 i := Set.mem_biUnion (s := (Finset.Ico l (l + L) : Set ℕ)) hi hμ
  simp only [hj, ↓reduceIte, Set.indicator_of_mem hmem, Pi.one_apply]
  exact hC.le_one α j μ

private theorem w344551 (hS : w416668) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ (e : w561867 Unit Empty (Fin 2))
      (st : Fin 2 → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : Fin 2 → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      w780015 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.w514595 sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      ∀ (B' : w131897 → Box Q) (Z : w131897 → Box N), w369767 (v908891 B' Z) →
        w530770 ((w479061 e (fun α => (J α).tow223076.tow889322) u).Y (fun o => w961946 (B' o) (Z o)))
          (w851296 w.A.tow058570 B') ≤ (sc.T ^ c₁)⁻¹ := by
  obtain ⟨w067778, hK⟩ := w567058.w212482 hS (c₁ + 1)
  obtain ⟨w229224, w388331⟩ := w101317.w371930 (c₁ + 4)
  refine ⟨max w067778 w229224, ?_⟩
  intro c hc w sc g hR hG e st m l L q₀ N Q _ _ H hC J u hu B' Z w182151
  have w982931 : w067778 ≤ c := le_trans (le_max_left _ _) hc
  have hcR : w229224 ≤ c := le_trans (le_max_right _ _) hc
  have hT : 100 ≤ sc.T := sc.w487912
  have w404670 : 0 < sc.T := by linarith
  have w857782 : 1 ≤ sc.T := by linarith
  have hβ : sc.T ^ c ≤ g.β := hR.2.2.2.1
  have w195375 : 1 ≤ g.β := le_trans (one_le_pow₀ w857782) hβ
  have hV : w369767 fun o => w961946 (B' o) (Z o) :=
    v477383.w723595 (w876560 (Q := Q) (N := N)) _ w182151
  have w328243 : H * sc.T ^ c * Q (e.lo ()) ≤ Q (e.up ()) := by
    have h := hC.w833329 ()
    have h1 : sc.T ^ c ≤ (g.β * sc.T) ^ c := pow_le_pow_left₀ w404670.le (by nlinarith) c
    have w152520 : 0 ≤ H := le_trans zero_le_one hC.w587268
    have w307765 : (0 : ℝ) ≤ Q (e.lo ()) := Nat.cast_nonneg _
    calc H * sc.T ^ c * Q (e.lo ()) ≤ H * (g.β * sc.T) ^ c * 1 * Q (e.lo ()) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 w152520) w307765
      _ ≤ Q (e.up ()) := h
  have hcard : (Fintype.card (Fin 2) : ℝ) ≤ 2 := by simp
  obtain ⟨-, w869096⟩ := w388331 c hcR e J hC.w587268 hu w328243 hR.1.1 _ hV
  have hB' : w369767 B' := (w250976.1 w182151).1
  have w254702 : ∀ P : Nat.Primes, w225675 (w851296 (w.A.res P) B') ≤ sc.T := by
    intro P
    have hH : w357961.w080701.H B' ≤ sc.T ^ 2 := by
      rw [w293663 hB', Fintype.card_pi]
      simp only [ZMod.card]
      rw [Nat.cast_prod, Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α)))]
      calc ∑ α, Real.log (Q α : ℝ) ≤ ∑ _α : Fin 2, sc.T / 100 := Finset.sum_le_sum fun α _ => hC.w328857 α
        _ = 2 * (sc.T / 100) := by simp
        _ ≤ sc.T ^ 2 := by nlinarith
    have h2 := w761826 (W := w.A.res P) hB'.1
    nlinarith [w603083 (w851296 (w.A.res P) B')]
  refine (hK c w982931 w sc g hR hG m l L q₀ N Q hC.prime hC.w775467 hC.w599225 hC.w773369 hC.depth hC.w265841
    hC.w118401 hC.w328857 hC.w311812 hcard B' Z w182151 _ ((sc.T ^ (c₁ + 1))⁻¹) (by positivity) ?_).trans ?_
  · refine w883580.v052466.w953472.mono sc.ω w869096 ?_ ?_
    · have h4 : (4 : ℝ) ≤ sc.T ^ (c₁ + 4) := le_trans (by linarith) (le_self_pow₀ w857782 (by omega))
      rw [one_div]
      exact inv_anti₀ (by norm_num) h4
    · intro P _ hP E hE hpr
      obtain ⟨hd, -⟩ := hP E ⟨hE, hpr⟩
      have hmono := w629339 w e P sc.n st (w567058.w314290 g m l L) (fun α => (J α).w321324)
        (w067030 g hC.depth l L) (w094182 hC) u E hE B' hB'.1
      set F := w851296 (w.A.res P) B'
      set y := w.v439092 P sc.n (st (e.up ())) (fun ω => E (e.up ()) ω + ((u : ℤ) : ZMod ((P : ℕ) ^ sc.n)) *
        E (e.lo ()) ω) ⊞₂ w.v439092 P sc.n (st (e.lo ())) (E (e.lo ()))
      set x := w.A.w420401 P ((w479061 e (fun α => (J α).tow223076.tow889322) u).Y fun o => w961946 (B' o) (Z o))
      have hlip : w530770 x F ≤ w530770 y F + w225675 F * dist x y := by
        have h := w366186 F x y
        rw [w044525 F x, w044525 F y] at h
        linarith [(abs_le.1 h).2]
      have w728137 : w225675 F * dist x y ≤ sc.T * (sc.T ^ (c₁ + 4))⁻¹ :=
        mul_le_mul (w254702 P) hd dist_nonneg w404670.le
      have hnum : sc.T * (sc.T ^ (c₁ + 4))⁻¹ ≤ (sc.T ^ (c₁ + 1))⁻¹ := by
        have hp : sc.T ^ (c₁ + 4) = sc.T ^ (c₁ + 1) * sc.T * sc.T ^ 2 := by ring
        have w944431 : 1 ≤ sc.T ^ 2 := one_le_pow₀ w857782
        have hA : 0 < sc.T ^ (c₁ + 1) := by positivity
        rw [hp, mul_inv, mul_inv, ← mul_assoc]
        calc sc.T * ((sc.T ^ (c₁ + 1))⁻¹ * sc.T⁻¹) * (sc.T ^ 2)⁻¹ = (sc.T ^ (c₁ + 1))⁻¹ * (sc.T ^ 2)⁻¹ := by
              field_simp
          _ ≤ (sc.T ^ (c₁ + 1))⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ w944431) (inv_nonneg.2 hA.le)
          _ = (sc.T ^ (c₁ + 1))⁻¹ := mul_one _
      linarith
  · have hp : sc.T ^ (c₁ + 1) = sc.T ^ c₁ * sc.T := pow_succ _ _
    have hA : 0 < sc.T ^ c₁ := by positivity
    rw [hp, mul_inv]
    have hTi : sc.T⁻¹ * 2 ≤ 1 := by rw [inv_mul_le_iff₀ w404670]; linarith
    nlinarith [inv_pos.2 hA]

theorem w307238 (hS : w416668) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl w776805 σ : Type} [Fintype Pl] [Fintype w776805] [Fintype σ] [DecidableEq σ] (e : w561867 Pl w776805 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      w780015 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.w514595 sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      ∀ (B' : w131897 → Box Q) (Z : w131897 → Box N), w369767 (v908891 B' Z) →
        w530770 ((w479061 e (fun α => (J α).tow223076.tow889322) u).Y (fun o => w961946 (B' o) (Z o)))
          (w851296 w.A.tow058570 B') ≤ (sc.T ^ c₁)⁻¹ := by
  obtain ⟨c₂, h₂⟩ := w344551 hS (c₁ + 2)
  obtain ⟨c₃, h₃⟩ := w920300.v476208.w868051 hS (c₁ + 2)
  refine ⟨max (max c₂ c₃) 10, ?_⟩
  intro c hc w sc g hR hG Pl w776805 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC J u hu B' Z w182151
  have hc₂ : c₂ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hc₃ : c₃ ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have w450995 : 10 ≤ c := le_trans (le_max_right _ _) hc
  have hT : 100 ≤ sc.T := sc.w487912
  have w857782 : 1 ≤ sc.T := by linarith
  have w404670 : 0 < sc.T := by linarith
  rw [w920300.w302344.w192830 e _ u B' Z w182151]
  have hP : ∀ π : Pl, w530770 ((w479061 w567058.w581582 (fun i => (J (w567058.w109165 e π i)).tow223076.tow889322) u).Y
          (fun o => w961946 (fun i => B' o (w567058.w109165 e π i)) (fun i => Z o (w567058.w109165 e π i))))
          (w851296 w.A.tow058570 fun o i => B' o (w567058.w109165 e π i)) ≤ (sc.T ^ (c₁ + 2))⁻¹ := fun π =>
    h₂ c hc₂ w sc g hR hG w567058.w581582 (fun i => st (w567058.w109165 e π i)) m l L q₀
      (fun i => N (w567058.w109165 e π i)) (fun i => Q (w567058.w109165 e π i)) H
      (w567058.w314683 e hC π) (fun i => J (w567058.w109165 e π i)) u hu _ _
      (w567058.w988908 e w182151 π)
  have hI : ∀ i : w776805, w530770 ((J (e (Sum.inr i))).tow223076.tow889322.Y (fun o => w961946 (B' o) (Z o) (e (Sum.inr i))))
          (w851296 w.A.tow058570 fun o => B' o (e (Sum.inr i))) ≤ (sc.T ^ (c₁ + 2))⁻¹ := by
    intro i
    set α := e (Sum.inr i) with hα
    have w286148 : w369767 (v908891 (fun o => B' o α) (fun o => Z o α)) := by
      let φ : (Box Q × Box N) →+ ZMod (Q α) × ZMod (N α) :=
        (Pi.evalAddMonoidHom (fun β => ZMod (Q β)) α).prodMap (Pi.evalAddMonoidHom (fun β => ZMod (N β)) α)
      have hφ : Function.Surjective φ := fun y =>
        ⟨(Pi.single α y.1, Pi.single α y.2), by simp [φ]⟩
      exact v477383.w723595 (w567058.w276165 φ hφ) _ w182151
    have w586426 : (N α : ℝ) * sc.T ^ 10 ≤ Q α := by
      refine le_trans ?_ (hC.w118401 α)
      gcongr
    have w119461 : Real.log (Q α) ≤ sc.T / 2 := by
      have := hC.w328857 α
      linarith
    have hβ : 1 ≤ g.β := le_trans (one_le_pow₀ w857782) hR.2.2.2.1
    have w579846 : (g.β * sc.T) ^ c₃ ≤ sc.G :=
      le_trans (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hβ w857782) hc₃) hG
    have hN₃ : (q₀ : ℝ) ^ m * sc.T ^ c₃ ≤ N α :=
      le_trans (by gcongr) (hC.w265841 α)
    have h := h₃ w sc g (w111917.mono hc₃ hR) w579846 q₀ hC.prime hC.w775467 l L hC.w599225 hC.w773369 (st α) m
      hC.depth (hC.w321324 α) (hC.le_one α) (hC.tiles α) (hC.supp α) (N α) hN₃ (Q α) w586426 w119461 (J α)
      (fun o => B' o α) (fun o => Z o α) w286148
    have hY : (fun o => w961946 (B' o) (Z o) α) = v156606 (fun o => B' o α) (w136914 fun o => Z o α) := by
      funext o
      simp [w961946, v156606, w136914]
    rw [hY]
    exact h
  have w039680 : (Fintype.card Pl : ℝ) * 2 + Fintype.card w776805 = Fintype.card σ := by
    have h := Fintype.card_congr e
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
    exact_mod_cast h
  have w940100 : (Fintype.card σ : ℝ) ≤ sc.T := by
    refine hC.card_le.trans ?_
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hsP := Finset.sum_le_sum fun π (_ : π ∈ Finset.univ) => hP π
  have w939158 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hI i
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsP w939158
  set a := (sc.T ^ c₁)⁻¹ with ha
  have ha0 : 0 < a := by positivity
  have e2 : (sc.T ^ (c₁ + 2))⁻¹ = a * sc.T⁻¹ * sc.T⁻¹ := by
    rw [show c₁ + 2 = c₁ + 1 + 1 by ring, pow_succ, pow_succ, mul_inv, mul_inv]
  rw [e2] at hsP w939158
  have hPl : (0 : ℝ) ≤ Fintype.card Pl := Nat.cast_nonneg _
  have w630816 : (0 : ℝ) ≤ Fintype.card w776805 := Nat.cast_nonneg _
  have hsum : ((Fintype.card Pl : ℝ) + Fintype.card w776805) ≤ sc.T := by linarith
  have w414016 : ((Fintype.card Pl : ℝ) + Fintype.card w776805) * (a * sc.T⁻¹ * sc.T⁻¹) ≤ a * sc.T⁻¹ := by
    calc ((Fintype.card Pl : ℝ) + Fintype.card w776805) * (a * sc.T⁻¹ * sc.T⁻¹)
        ≤ sc.T * (a * sc.T⁻¹ * sc.T⁻¹) := mul_le_mul_of_nonneg_right hsum (by positivity)
      _ = a * sc.T⁻¹ := by field_simp
  have hTi : a * sc.T⁻¹ ≤ a := by
    have : sc.T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ w857782
    nlinarith
  nlinarith

end w920300.v307400.w113893
