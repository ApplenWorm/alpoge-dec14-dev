module

public import P.M58629
public import P.M85243
public import P.M24752
public import P.M52190
public import P.M15707
public import P.M93821

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400.w787148

open w883580 w357961 w357961.w080701 w357961.w080701.w063112 w903466 w920300.w502244 w920300.v307400

theorem w706978 {σ : Type} [Fintype σ] [DecidableEq σ] {M : σ → ℕ} [∀ α, NeZero (M α)] {X : w131897 → w920300.w502244.Box M}
    (hX : w369767 X) : H X = ∑ α, Real.log (M α) := by
  rw [hX.H]
  simp only [w920300.w502244.Box, Fintype.card_pi, ZMod.card, Nat.cast_prod]
  exact Real.log_prod fun α _ => by exact_mod_cast NeZero.ne (M α)

theorem w121288 {c : ℕ} {sc : w816080} {g : w566519} {Pl w776805 σ : Type} [Fintype σ] {e : w561867 Pl w776805 σ}
    {st : σ → ℕ → ℝ → ℝ≥0} {m l L q₀ : ℕ} {N Q : σ → ℕ} {H₀ : ℝ} (hC : w780015 c sc g e st m l L q₀ N Q H₀) :
    (Fintype.card σ : ℝ) ≤ sc.T := by
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  refine hC.card_le.trans ?_
  calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
    _ = sc.T := Real.rpow_one _

theorem w679795 {c : ℕ} {sc : w816080} {g : w566519} {Pl w776805 σ : Type} [Fintype σ] [DecidableEq σ]
    {e : w561867 Pl w776805 σ} {st : σ → ℕ → ℝ → ℝ≥0} {m l L q₀ : ℕ} {N Q : σ → ℕ} [∀ α, NeZero (N α)]
    [∀ α, NeZero (Q α)] {H₀ : ℝ} (hC : w780015 c sc g e st m l L q₀ N Q H₀) {Z : w131897 → w920300.w502244.Box N} (w512847 : w369767 Z)
    {X : w131897 → w920300.w502244.Box Q} (hX : w369767 X) : H Z + H X ≤ sc.T ^ 2 := by
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have w236722 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ w857782
  have w068227 : ∀ α, Real.log (N α) ≤ Real.log (Q α) := fun α => by
    have w595136 : (0 : ℝ) < N α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (N α))
    have h1 := hC.w118401 α
    have h2 : (N α : ℝ) * 1 ≤ N α * sc.T ^ c := mul_le_mul_of_nonneg_left w236722 w595136.le
    exact Real.log_le_log w595136 (by linarith)
  have hQ : ∑ α, Real.log (Q α) ≤ Fintype.card σ * (sc.T / 100) := by
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hC.w328857 α
      _ = _ := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hN : ∑ α, Real.log (N α) ≤ ∑ α, Real.log (Q α) := Finset.sum_le_sum fun α _ => w068227 α
  have hc := w121288 hC
  have h3 : (Fintype.card σ : ℝ) * (sc.T / 100) ≤ sc.T * (sc.T / 100) :=
    mul_le_mul_of_nonneg_right hc (by linarith)
  have h4 : sc.T * (sc.T / 100) * 2 ≤ sc.T ^ 2 := by nlinarith
  rw [w706978 w512847, w706978 hX]
  linarith

theorem w537643 {w : w883580.w178017} {sc : w816080} {Pl w776805 σ : Type} [Fintype σ] [DecidableEq σ]
    (e : w561867 Pl w776805 σ) (st : σ → ℕ → ℝ → ℝ≥0) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)]
    (J : ∀ α, w.w514595 sc (Q α) (st α)) (u : ℤ) (Z : w131897 → w920300.w502244.Box N) (w512847 : w369767 Z) (B : w036615) (w182151 : B.Is Z) {o : ℝ}
    (w762256 : ∀ B' : w131897 → w920300.w502244.Box Q, w369767 (v908891 B' Z) →
      dist ((w479061 e (fun α => (J α).tow223076.tow889322) u).Y (fun o => w961946 (B' o) (Z o)) ⊞₂
          w851296 w.A.tow058570 B')
        ((w828377 e (fun α => (J α).tow223076.tow889322) u N).Y Z ⊞₂ w851296 w.A.tow058570 B') ≤ o)
    (htop : ∀ B' : w131897 → w920300.w502244.Box Q, w369767 B' → H Z + H B' ≤ sc.T ^ 2) :
    -(∑ α, w604244 sc.n (st α)) - Fintype.card σ * (100 * sc.e * sc.T ^ 2) - sc.T * o ≤
      w530770 ((w828377 e (fun α => (J α).tow223076.tow889322) u N).Y Z) (B.v480196 w.A.tow058570) := by
  have w942751 : Setoid.ker Z = B.v910903 := w182151
  obtain ⟨E, I', hd, hE, w653040⟩ := w945056 (w920300.w502244.Box Q) B.I
  have w213914 : w369767 (w205776 B.g E) := hE.w205776 B.g
  have w347809 : (⟨B.g, I'⟩ : w036615).Is (w205776 B.g E) := by
    have := w745077 w653040 B.g
    simpa [w036615.move, w036615.v114596] using this
  have w895873 : Setoid.ker (w205776 B.g E) = (⟨B.g, I'⟩ : w036615).v910903 := w347809
  have w104329 : (w036615.v114596 B.I).Is (w205776 B.g⁻¹ Z) := by
    have := w745077 w182151 B.g⁻¹
    rwa [w965917] at this
  have hind : Indep (w205776 B.g E) Z := by
    have h1 := (w188743 (w963161 w653040) (w963161 w104329) hd.symm).w205776 B.g
    rwa [w099624] at h1
  have hP : w369767 (v908891 (w205776 B.g E) Z) := w250976.2 ⟨w213914, w512847, hind⟩
  have hsplit : (w036615.mk B.g (B.I ∪ I')).v265048 B ⟨B.g, I'⟩ := w352282.w765380 B.g hd
  set B' := w205776 B.g E with hB'
  set W := w.A.tow058570 with hW
  set B₀ : w036615 := w036615.mk B.g (B.I ∪ I') with hB₀
  set B₂ : w036615 := ⟨B.g, I'⟩ with hB₂
  set F := w851296 W B' with hF
  set x := (w828377 e (fun α => (J α).tow223076.tow889322) u N).Y Z with hx
  set y := (w479061 e (fun α => (J α).tow223076.tow889322) u).Y (fun o => w961946 (B' o) (Z o)) with hy
  have w234761 := hsplit.w076362 (W := W)
  have w337865 : B.top W = w851296 W Z := by
    show W.F (w142571.F B.v910903) = W.F (w142571.F (Setoid.ker Z))
    rw [w942751]
  have w841570 : B₂.top W = F := by
    show W.F (w142571.F B₂.v910903) = W.F (w142571.F (Setoid.ker B'))
    rw [w895873]
  have w315088 : B.v480196 W = F ⊞₂ B₀.v480196 W := by rw [w234761.2.2, w841570]
  have w286148 : B₀.top W = w851296 W (v908891 B' Z) := by rw [w234761.1, w337865, w841570, w661912, (w878789 hind).1]
  have w740234 : w225675 (B₀.top W) ^ 2 ≤ sc.T ^ 2 := by
    rw [w286148, w761826 hP.1]
    have h1 := w011795 w213914.1 w512847.1
    have h2 := htop B' w213914
    linarith
  have w941451 : v050344 Z x := (w828377 e (fun α => (J α).tow223076.tow889322) u N).fix Z w512847
  have hxB : B.w662836 x := v050344.on w941451 (Eq.symm w942751).le
  have hx0 : B₀.w662836 x := hsplit.on hxB
  have w392273 : B₂.w662836 F := by
    have := (w036615.w208856 (W := W) B₂).1
    rwa [w841570] at this
  have hF0 : B₀.w662836 F := hsplit.symm.on w392273
  have w339905 : B₀.v480196 W ⊞₂ B₀.top W = 0 := w352282.v431133 B₀
  have w081924 : w530770 (B₀.v480196 W) (x ⊞₂ F) = w530770 (B₀.v480196 W) x + w530770 (B₀.v480196 W) F :=
    w478944.w772878 w339905 (w352282.w044284 hx0).symm (w352282.w044284 hF0).symm
  have w254702 : w225675 (B₀.v480196 W) ≤ sc.T := by
    have h1 := (w098175 w339905).1
    have h2 := w603083 (B₀.v480196 W)
    have hT : (0 : ℝ) ≤ sc.T := by linarith [sc.w487912]
    rw [h1] at w740234
    nlinarith
  have hxF : w530770 x F = 0 := by
    rw [w044525]
    have := w352282.w437832 hind (w386961 w213914.1) (w866599 w213914.1) (w140289 Z).1.zero w941451
    simpa using this
  have h1 : w530770 x F + w530770 x (B₀.v480196 W) ≤ w530770 x (B.v480196 W) := by
    rw [w315088]
    exact w828581 x F _
  have hd' := w762256 B' hP
  have hlip := w366186 (B₀.v480196 W) (y ⊞₂ F) (x ⊞₂ F)
  have hnd : w225675 (B₀.v480196 W) * dist (y ⊞₂ F) (x ⊞₂ F) ≤ sc.T * o :=
    mul_le_mul w254702 hd' dist_nonneg (by linarith [sc.w487912])
  have h2 : w530770 (B₀.v480196 W) y + w530770 (B₀.v480196 W) F ≤ w530770 (B₀.v480196 W) (y ⊞₂ F) := w828581 _ _ _
  have hV : w369767 fun o => w961946 (B' o) (Z o) := v477383.w723595 w876560 _ hP
  have hS : w369767 fun o => e.w381272 u (w961946 (B' o) (Z o)) :=
    v477383.w723595 (e.w259327 u) _ hV
  have w734129 : ∀ α, w369767 fun o => e.w381272 u (w961946 (B' o) (Z o)) α :=
    ((w834876 (E := fun α o => e.w381272 u (w961946 (B' o) (Z o)) α)).1 hS).1
  set f : σ → w.A.M.F := fun α => (J α).tow223076.tow889322.Y fun o => e.w381272 u (w961946 (B' o) (Z o)) α with hf
  have hyf : y = w381257 Finset.univ f := rfl
  have h4 : ∑ α, w530770 (B₀.v480196 W) (f α) ≤ w530770 (B₀.v480196 W) y := by
    rw [hyf]
    exact w667358 _ Finset.univ f
  have h5 : ∀ α, -w604244 sc.n (st α) - 100 * sc.e * sc.T ^ 2 ≤ w530770 (B₀.v480196 W) (f α) := fun α => by
    rw [w044525]
    exact w178017.w514595.w390090 w (J α) (w734129 α) B₀ w740234
  have w911673 : ∑ α, (-w604244 sc.n (st α) - 100 * sc.e * sc.T ^ 2) ≤ ∑ α, w530770 (B₀.v480196 W) (f α) :=
    Finset.sum_le_sum fun α _ => h5 α
  have h7 : ∑ α, (-w604244 sc.n (st α) - 100 * sc.e * sc.T ^ 2) =
      -(∑ α, w604244 sc.n (st α)) - Fintype.card σ * (100 * sc.e * sc.T ^ 2) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have w376869 : w530770 x (B₀.v480196 W) = w530770 (B₀.v480196 W) x := w044525 _ _
  have w004267 := (abs_le.1 hlip).2
  linarith

end w920300.v307400.w787148
