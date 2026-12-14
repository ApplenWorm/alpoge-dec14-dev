module

public import P.M04396
public import P.M08298
public import P.M67785
public import P.M14974
public import P.M59184
public import P.M89781
public import P.M62551
public import P.M70864
public import P.M38826
public import P.M03621
public import P.M48550

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w648824

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017} {sc : w816080} {σ σ₁ σ₀ : Type} [Fintype σ] [DecidableEq σ] [Fintype σ₁]
  [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀] {q : σ → ℕ} [∀ α, NeZero (q α)]


private theorem w984908 {Γ Δ Φ : Type} [Fintype Γ] [Fintype Δ] [Fintype Φ] (E : Γ ≃ Δ × Φ) :
    v527728 fun a => (E a).1 := by
  intro c
  have h1 : Nat.card {a // (E a).1 = c} = Nat.card {b : Δ × Φ // b.1 = c} :=
    Nat.card_congr (E.subtypeEquiv fun _ => Iff.rfl)
  have h2 : Nat.card {b : Δ × Φ // b.1 = c} = Fintype.card Φ := by
    rw [Nat.card_congr (⟨fun b => b.1.2, fun f => ⟨(c, f), rfl⟩, fun b => by
      obtain ⟨⟨w747348, w583709⟩, hb⟩ := b
      simp only at hb
      subst hb
      rfl, fun _ => rfl⟩ : {b : Δ × Φ // b.1 = c} ≃ Φ)]
    exact Nat.card_eq_fintype_card
  rw [h1, h2, Fintype.card_congr E, Fintype.card_prod, mul_comm]

private theorem w699259 {Γ Δ Φ : Type} [Fintype Γ] [Fintype Δ] [Fintype Φ] (E : Γ ≃ Δ × Φ) :
    v527728 fun a => (E a).2 :=
  w984908 (E.trans (Equiv.prodComm Δ Φ))

private theorem w126060 {τ : Type} {Q q : τ → ℕ} (d : ∀ i, ZMod (q i)) :
    Function.Bijective fun a : (∀ i, ZMod (Q i)) => w961946 a d := by
  refine ⟨fun a b hab => funext fun i => ?_, fun b => ⟨fun i => b i - ((d i).val : ZMod (Q i)), ?_⟩⟩
  · have := congrFun hab i
    simpa [w961946] using this
  · funext i
    simp [w961946]

private theorem w059082 {σ σ₁ σ₀ : Type} [Fintype σ] [DecidableEq σ] [Fintype σ₁]
    [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀] (e : σ ≃ σ₁ ⊕ σ₀) {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    (A : w131897 → ∀ α, Γ α) (hA : w369767 A) (u : σ → w.A.M.F)
    (hu : ∀ α, v050344 (fun o => A o α) (u α) ∧ (u α).v463997 = 0) :
    w381257 Finset.univ u =
      w381257 Finset.univ (fun i => u (e.symm (Sum.inl i))) ⊞₂ w381257 Finset.univ (fun j => u (e.symm (Sum.inr j))) := by
  obtain ⟨𝒦, w209780, hmem, -⟩ := w525773 (W := w.A.tow058570)
    ((w834876 (E := fun α o => A o α)).1 hA).2 (x := u) (fun α => ⟨w518011 (hu α).2, (hu α).1⟩)
  rw [w209780.w909269 e.symm.toEmbedding hmem (fun a ha => absurd ⟨e a, by simp⟩ ha)]
  exact w534608 w209780 (u := u ∘ e.symm) (fun s => hmem _)

private theorem w820569 {τ : Type} [Fintype τ] [DecidableEq τ]
    {a : τ → ℕ → ℝ → ℝ≥0} {q₁ : τ → ℕ} [∀ i, NeZero (q₁ i)] {Q Q' : τ → ℕ} [∀ i, NeZero (Q i)] [∀ i, NeZero (Q' i)]
    (hQ : Q' = Q) (J' : ∀ i, w.w514595 sc (Q' i) (a i)) (J : ∀ i, w.w514595 sc (Q i) (a i))
    (w513829 : ∀ i, HEq (J' i) (J i)) (y : w889322 w (∀ i, ZMod (q₁ i))) {ε : ℝ}
    (h : Le w961946 (w889322.v361912 fun i => (J' i).tow223076.tow889322) y ε) :
    Le w961946 (w889322.v361912 fun i => (J i).tow223076.tow889322) y ε := by
  subst hQ
  have w303204 : J' = J := funext fun i => eq_of_heq (w513829 i)
  subst w303204
  exact h

private theorem w808972 {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.w514595 sc q a)
    (ha : ∀ m μ, a m μ = 0) {X : w131897 → ZMod q} (hX : w369767 X) : w225675 (J.Y X) ≤ sc.e := by
  obtain ⟨P, w572634, hP⟩ := v052466.w953472.exists sc.ω (J.names X hX) sc.w061857
  obtain ⟨E, hE⟩ := J.w624427 w hX P w572634
  have hd := hP E (w239044.mono hE (by linarith [sc.w282656]))
  have h7 := sc.ω.w899016 P w572634
  have hlo : sc.lo ≤ (P : ℝ) := (sc.w694196 P w572634).1
  have hc : w225675 (w.v439092 P sc.n a E) ^ 2 = w081091 sc.n a a := by
    rw [← w206583, w.w747061 P h7 J.w321324 J.w321324 (w239044.w405995 hE), w577445 w.w012600 hlo J.supp J.supp]
  have h0 : w081091 sc.n a a = 0 := by
    have : a = fun _ _ => 0 := funext fun m => funext fun μ => ha m μ
    subst this
    simp [w081091]
  have hc0 : w225675 (w.v439092 P sc.n a E) = 0 := by
    rw [h0] at hc
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hc
  have hxc : |w225675 (J.Y X) - w225675 (w.v439092 P sc.n a E)| ≤ sc.e := by
    rw [← w357961.v746865.w466093 P (J.Y X)]
    exact (abs_dist_sub_le _ _ 0).trans hd
  rw [hc0, sub_zero] at hxc
  exact (le_abs_self _).trans hxc

private theorem w190147 {τ : Type} [Fintype τ] [DecidableEq τ] {Γ : τ → Type} [∀ j, Fintype (Γ j)]
    (A : w131897 → ∀ j, Γ j) (hA : w369767 A) (u : τ → w.A.M.F)
    (hu : ∀ j, v050344 (fun o => A o j) (u j) ∧ (u j).v463997 = 0) :
    dist (w381257 Finset.univ u) 0 = √(∑ j, w225675 (u j) ^ 2) := by
  have hI := ((w834876 (E := fun j o => A o j)).1 hA).2
  have h0 : ∀ j, (0 : w.A.M.F) ∈ w816920 w.A (fun o => A o j) := fun j => (w471628 w.A _).1
  have hd := (w734171 w.A hI (x := u) (x' := fun _ => 0) (fun j => ⟨(hu j).1, (hu j).2⟩) h0).1
  rw [w728385 (fun _ _ => rfl)] at hd
  have hn : ∀ k, dist (u k) 0 = w225675 (u k) := fun k => rfl
  simp only [hn] at hd
  rw [← hd, Real.sqrt_sq dist_nonneg]

def w313860 (e : σ ≃ σ₁ ⊕ σ₀) (q : σ → ℕ) :
    (∀ α, ZMod (q α)) ≃ (∀ i, ZMod (q (e.symm (Sum.inl i)))) × (∀ j, ZMod (q (e.symm (Sum.inr j)))) :=
  (Equiv.piCongrLeft (fun α => ZMod (q α)) e.symm).symm.trans
    (Equiv.sumPiEquivProdPi fun s => ZMod (q (e.symm s)))

theorem w770229 (e : σ ≃ σ₁ ⊕ σ₀) :
    v527728 fun X : (∀ α, ZMod (q α)) => (w313860 e q X).1 :=
  w984908 (w313860 e q)

omit [Fintype σ] [DecidableEq σ] [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀] in
private theorem w799073 (e : σ ≃ σ₁ ⊕ σ₀) (q : σ → ℕ) (X : ∀ α, ZMod (q α)) (i : σ₁) :
    (w313860 e q X).1 i = X (e.symm (Sum.inl i)) := rfl

omit [Fintype σ] [DecidableEq σ] [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀] in
private theorem w241637 (e : σ ≃ σ₁ ⊕ σ₀) (q : σ → ℕ) (X : ∀ α, ZMod (q α)) (j : σ₀) :
    (w313860 e q X).2 j = X (e.symm (Sum.inr j)) := rfl

def w130803 (e : σ ≃ σ₁ ⊕ σ₀) (y : w889322 w (∀ i, ZMod (q (e.symm (Sum.inl i))))) : w889322 w (∀ α, ZMod (q α)) :=
  v663963 (fun X => (w313860 e q X).1) (w770229 e) y

def w821806 (e : σ ≃ σ₁ ⊕ σ₀) (y : w889322 w (∀ α, ZMod (q α))) :
    w889322 w (∀ i, ZMod (q (e.symm (Sum.inl i)))) :=
  push (v663963 (w313860 e q).symm (w080701.w546029 _) y)

variable {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ}

theorem w808397 (e : σ ≃ σ₁ ⊕ σ₀) (y : w889322 w (∀ i, ZMod (q (e.symm (Sum.inl i)))))
    (hp0 : ∀ j m μ, p (e.symm (Sum.inr j)) m μ = 0)
    (hδ : 0 ≤ δ) (h : w974681 sc (fun i => p (e.symm (Sum.inl i))) y lo U δ) :
    w974681 sc p (w130803 e y) lo U (δ + 300 * sc.e) := by
  intro Q _ hQ hQl J
  have h1 := h (fun i => Q (e.symm (Sum.inl i))) (fun i => hQ _) (fun i => hQl _)
    (fun i => J (e.symm (Sum.inl i)))
  refine ⟨fun d => w126060 d, fun A X w611673 => ?_⟩
  let E : (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) ≃ (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) :=
    { toFun := fun pr => (w961946 pr.1 pr.2, pr.2)
      invFun := fun pr => (fun α => pr.1 α - ((pr.2 α).val : ZMod (Q α)), pr.2)
      left_inv := fun pr => by ext <;> simp [w961946]
      right_inv := fun pr => by ext <;> simp [w961946] }
  let A' : w131897 → ∀ α, ZMod (Q α) := fun o => w961946 (A o) (X o)
  have hA : w369767 A := w369767.comp w611673 (w984908 (Equiv.refl _))
  have hA' : w369767 A' := w369767.comp w611673 (w984908 E)
  have w721042 : w369767 fun o => ((w313860 e Q (A o)).1, (w313860 e q (X o)).1) :=
    w369767.comp w611673 (w984908
      (((w313860 e Q).prodCongr (w313860 e q)).trans (Equiv.prodProdProdComm _ _ _ _)))
  have w110546 := h1.2 (fun o => (w313860 e Q (A o)).1) (fun o => (w313860 e q (X o)).1) w721042
  have w539986 := ((w834876 (E := fun α o => A o α)).1 hA).1
  have w148014 := ((w834876 (E := fun α o => A' o α)).1 hA').1
  have hsA := w059082 e A hA (fun α => (J α).Y (fun o => A o α))
    (fun α => ⟨(J α).fix _ (w539986 α), (J α).mean _ (w539986 α)⟩)
  have w901043 := w059082 e A' hA' (fun α => (J α).Y (fun o => A' o α))
    (fun α => ⟨(J α).fix _ (w148014 α), (J α).mean _ (w148014 α)⟩)
  have w579418 : ∀ B : w131897 → ∀ α, ZMod (Q α), w369767 B →
      dist (w381257 Finset.univ fun j => (J (e.symm (Sum.inr j))).Y (fun o => B o (e.symm (Sum.inr j)))) 0 ≤
        sc.e * √(Fintype.card σ₀) := by
    intro B hB
    have hB0 : w369767 fun o => (w313860 e Q (B o)).2 := w369767.comp hB (w699259 (w313860 e Q))
    have w819962 := ((w834876 (E := fun j o => (w313860 e Q (B o)).2 j)).1 hB0).1
    rw [w190147 (fun o => (w313860 e Q (B o)).2) hB0
      (fun j => (J (e.symm (Sum.inr j))).Y (fun o => B o (e.symm (Sum.inr j))))
      (fun j => ⟨(J _).fix _ (w819962 j), (J _).mean _ (w819962 j)⟩)]
    have hle : ∑ j, w225675 ((J (e.symm (Sum.inr j))).Y (fun o => B o (e.symm (Sum.inr j)))) ^ 2 ≤
        (sc.e * √(Fintype.card σ₀)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      calc ∑ j, w225675 ((J (e.symm (Sum.inr j))).Y (fun o => B o (e.symm (Sum.inr j)))) ^ 2
          ≤ ∑ _j : σ₀, sc.e ^ 2 := Finset.sum_le_sum fun j _ =>
            pow_le_pow_left₀ (w603083 _) (w808972 (J _) (hp0 j) (w819962 j)) 2
        _ = sc.e ^ 2 * Fintype.card σ₀ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    exact (Real.sqrt_le_sqrt hle).trans (Real.sqrt_sq (mul_nonneg sc.w126749.le (Real.sqrt_nonneg _))).le
  have hz := w579418 A hA
  have hz' := w579418 A' hA'
  show dist (w381257 Finset.univ (fun α => (J α).Y (fun o => A o α)) ⊞₂ y.Y _)
    (w381257 Finset.univ (fun α => (J α).Y (fun o => A' o α)) ⊞₂ y.Y _) ≤ _
  rw [hsA, w901043]
  set Y := y.Y fun o => (w313860 e q (X o)).1
  set P₁ := w381257 Finset.univ fun i => (J (e.symm (Sum.inl i))).Y (fun o => A o (e.symm (Sum.inl i)))
  set P₁' := w381257 Finset.univ fun i => (J (e.symm (Sum.inl i))).Y (fun o => A' o (e.symm (Sum.inl i)))
  set P₀ := w381257 Finset.univ fun j => (J (e.symm (Sum.inr j))).Y (fun o => A o (e.symm (Sum.inr j)))
  set w232954 := w381257 Finset.univ fun j => (J (e.symm (Sum.inr j))).Y (fun o => A' o (e.symm (Sum.inr j)))
  have w850461 : dist (P₁ ⊞₂ Y) (P₁' ⊞₂ Y) ≤ δ * √(Fintype.card σ₁) := w110546
  have w424931 : ∀ a b : w.A.M.F, dist ((a ⊞₂ b) ⊞₂ Y) (a ⊞₂ Y) ≤ dist b 0 := fun a b => by
    refine (w849039.w478103 _ _ _).trans ?_
    calc dist (a ⊞₂ b) a = dist (a ⊞₂ b) (a ⊞₂ 0) := by rw [w360789]
      _ ≤ dist b 0 := w181844.w478103 _ _ _
  have w631905 : dist ((P₁ ⊞₂ P₀) ⊞₂ Y) ((P₁' ⊞₂ w232954) ⊞₂ Y) ≤
      sc.e * √(Fintype.card σ₀) + δ * √(Fintype.card σ₁) + sc.e * √(Fintype.card σ₀) := by
    calc _ ≤ dist ((P₁ ⊞₂ P₀) ⊞₂ Y) (P₁ ⊞₂ Y) + dist (P₁ ⊞₂ Y) (P₁' ⊞₂ Y) + dist (P₁' ⊞₂ Y) ((P₁' ⊞₂ w232954) ⊞₂ Y) :=
          dist_triangle4 _ _ _ _
      _ ≤ _ := by
        gcongr
        · exact (w424931 _ _).trans hz
        · rw [dist_comm]; exact (w424931 _ _).trans hz'
  refine w631905.trans ?_
  have hcard : Fintype.card σ = Fintype.card σ₁ + Fintype.card σ₀ := by
    rw [Fintype.card_congr e, Fintype.card_sum]
  have h0 : √(Fintype.card σ₀ : ℝ) ≤ √(Fintype.card σ) :=
    Real.sqrt_le_sqrt (by rw [hcard]; push_cast; linarith [(Nat.cast_nonneg (Fintype.card σ₁) : (0 : ℝ) ≤ _)])
  have w860464 : √(Fintype.card σ₁ : ℝ) ≤ √(Fintype.card σ) :=
    Real.sqrt_le_sqrt (by rw [hcard]; push_cast; linarith [(Nat.cast_nonneg (Fintype.card σ₀) : (0 : ℝ) ≤ _)])
  have he := sc.w126749
  have hsq : 0 ≤ √(Fintype.card σ : ℝ) := Real.sqrt_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left w860464 hδ, mul_le_mul_of_nonneg_left h0 he.le]

theorem w574675 (e : σ ≃ σ₁ ⊕ σ₀) (y : w889322 w (∀ α, ZMod (q α))) {Q₀ : σ₀ → ℕ} [∀ j, NeZero (Q₀ j)]
    (w686030 : ∀ j, (q (e.symm (Sum.inr j)) : ℝ) * sc.T ^ 10 ≤ Q₀ j)
    (w648076 : ∀ j, lo ≤ Real.log (Q₀ j) ∧ Real.log (Q₀ j) ≤ U)
    (w791330 : ∀ j, w.w514595 sc (Q₀ j) (p (e.symm (Sum.inr j)))) (h : w974681 sc p y lo U δ) :
    w974681 sc (fun i => p (e.symm (Sum.inl i))) (w821806 e y) lo U
      (δ * √((Fintype.card σ : ℝ) / Fintype.card σ₁)) := by
  intro Q₁ _ hQ₁ w824979 J₁
  by_cases hc : Fintype.card σ₁ = 0
  · have : IsEmpty σ₁ := Fintype.card_eq_zero_iff.1 hc
    refine ⟨fun d => w126060 d, fun A X _ => ?_⟩
    have w611673 : (fun o => w961946 (A o) (X o)) = A := funext fun o => funext fun i => isEmptyElim i
    rw [w611673, dist_self, hc]
    simp
  have hc0 : (0 : ℝ) < Fintype.card σ₁ := by exact_mod_cast Nat.pos_of_ne_zero hc
  have hS : ∀ s, NeZero (Sum.elim Q₁ Q₀ s) := fun s => by cases s <;> dsimp only [Sum.elim_inl, Sum.elim_inr] <;> infer_instance
  let Q : σ → ℕ := fun α => Sum.elim Q₁ Q₀ (e α)
  have w083894 : ∀ α, NeZero (Q α) := fun α => hS (e α)
  let K : ∀ s, w.w514595 sc (Sum.elim Q₁ Q₀ s) (p (e.symm s)) := fun s =>
    Sum.rec (motive := fun s => w.w514595 sc (Sum.elim Q₁ Q₀ s) (p (e.symm s))) (fun i => J₁ i) (fun j => w791330 j) s
  let J : ∀ α, w.w514595 sc (Q α) (p α) := fun α =>
    cast (congrArg (fun b => w.w514595 sc (Q α) b) (congrArg p (e.symm_apply_apply α))) (K (e α))
  have hJK : ∀ α, HEq (J α) (K (e α)) := fun α => cast_heq _ _
  have w034466 : ∀ s, (q (e.symm s) : ℝ) * sc.T ^ 10 ≤ ((Sum.elim Q₁ Q₀ s : ℕ) : ℝ) := by
    intro s; cases s with
    | inl i => exact hQ₁ i
    | inr j => exact w686030 j
  have hsL : ∀ s, lo ≤ Real.log ((Sum.elim Q₁ Q₀ s : ℕ) : ℝ) ∧ Real.log ((Sum.elim Q₁ Q₀ s : ℕ) : ℝ) ≤ U := by
    intro s; cases s with
    | inl i => exact w824979 i
    | inr j => exact w648076 j
  have hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α := fun α => by
    have := w034466 (e α); rwa [e.symm_apply_apply] at this
  have hQl : ∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U := fun α => hsL (e α)
  have w649543 := h Q hQ hQl J
  have h2 := w854150 w649543 (w080701.w546029 (w313860 e q).symm)
  have h3 := w522502 h2 (w313860 e Q).symm
  have hfst : ∀ (pr : (∀ i, ZMod (Q (e.symm (Sum.inl i)))) × (∀ j, ZMod (Q (e.symm (Sum.inr j)))))
      (d : (∀ i, ZMod (q (e.symm (Sum.inl i)))) × (∀ j, ZMod (q (e.symm (Sum.inr j))))),
      ((w313860 e Q).symm.symm (w961946 ((w313860 e Q).symm pr) ((w313860 e q).symm d))).1 =
        w961946 pr.1 d.1 := by
    intro pr d
    funext i
    have h1 : (w313860 e Q).symm pr (e.symm (Sum.inl i)) = pr.1 i :=
      congrArg (fun z => z.1 i) ((w313860 e Q).apply_symm_apply pr)
    have h2 : (w313860 e q).symm d (e.symm (Sum.inl i)) = d.1 i :=
      congrArg (fun z => z.1 i) ((w313860 e q).apply_symm_apply d)
    show (w313860 e Q).symm pr (e.symm (Sum.inl i)) +
      (((w313860 e q).symm d (e.symm (Sum.inl i))).val : ZMod (Q (e.symm (Sum.inl i)))) = _
    rw [h1, h2]
    rfl
  have h4 := w432844 (w643525 := fun (a : ∀ i, ZMod (Q (e.symm (Sum.inl i))))
    (d : (∀ i, ZMod (q (e.symm (Sum.inl i)))) × (∀ j, ZMod (q (e.symm (Sum.inr j))))) => w961946 a d.1)
    (fun d => w126060 d.1) hfst h3
  have h5 := w892136 (w643525 := w961946) (fun _ _ => rfl) h4
  have hn : w623087 (push (v663963 (w313860 e Q).symm (v477383.w546029 (w313860 e Q).symm)
      (w889322.v361912 fun α => (J α).tow223076.tow889322)))
      (w889322.v361912 fun i => (J (e.symm (Sum.inl i))).tow223076.tow889322) 0 := by
    intro X₁ hX₁
    obtain ⟨V, hV, w021286⟩ := w264918 (∀ j, ZMod (Q (e.symm (Sum.inr j)))) hX₁.1
    have hp : w369767 (v908891 X₁ V) :=
      w369767.comp (w250976.2 ⟨hV, hX₁, w021286⟩) (w080701.w546029 (Equiv.prodComm _ _))
    rw [w870069 _ X₁ V hp]
    let A : w131897 → ∀ α, ZMod (Q α) := fun o => (w313860 e Q).symm (X₁ o, V o)
    have hA : w369767 A := w369767.comp hp (w080701.w546029 (w313860 e Q).symm)
    have w539986 := ((w834876 (E := fun α o => A o α)).1 hA).1
    have hsplit := w059082 e A hA (fun α => (J α).Y (fun o => A o α))
      (fun α => ⟨(J α).fix _ (w539986 α), (J α).mean _ (w539986 α)⟩)
    have hA1 : ∀ i, (fun o => A o (e.symm (Sum.inl i))) = fun o => X₁ o i := fun i => funext fun o =>
      congrArg (fun z => z.1 i) ((w313860 e Q).apply_symm_apply (X₁ o, V o))
    have w671926 : ∀ j, (fun o => A o (e.symm (Sum.inr j))) = fun o => V o j := fun j => funext fun o =>
      congrArg (fun z => z.2 j) ((w313860 e Q).apply_symm_apply (X₁ o, V o))
    simp only [hA1, w671926] at hsplit
    have hY : (v663963 (w313860 e Q).symm (v477383.w546029 (w313860 e Q).symm)
        (w889322.v361912 fun α => (J α).tow223076.tow889322)).Y (v908891 X₁ V) =
        w381257 Finset.univ (fun α => (J α).Y (fun o => A o α)) := rfl
    rw [hY, hsplit]
    set P₁ := w381257 Finset.univ fun i => (J (e.symm (Sum.inl i))).Y fun o => X₁ o i with hP₁
    set P₀ := w381257 Finset.univ fun j => (J (e.symm (Sum.inr j))).Y fun o => V o j with hP₀
    have w309518 : P₁ = (w889322.v361912 fun i => (J (e.symm (Sum.inl i))).tow223076.tow889322).Y X₁ := rfl
    have w246597 : P₀ = (w889322.v361912 fun j => (J (e.symm (Sum.inr j))).tow223076.tow889322).Y V := rfl
    have w424197 : v050344 X₁ P₁ := w309518 ▸ (w889322.v361912 fun i => (J (e.symm (Sum.inl i))).tow223076.tow889322).fix X₁ hX₁
    have w436628 : v050344 V P₀ := w246597 ▸ (w889322.v361912 fun j => (J (e.symm (Sum.inr j))).tow223076.tow889322).fix V hV
    have w446135 : P₀.v463997 = 0 := w246597 ▸ (w889322.v361912 fun j => (J (e.symm (Sum.inr j))).tow223076.tow889322).mean V hV
    rw [w661912, w106827 w021286 (w063112.w656511 X₁) (w518011 w446135) w436628 w424197,
      w181844.w845051 w424197, ← w309518, dist_self]
  have w911673 := w879698 (w257263 h5 hn) (le_of_eq (by ring : δ * √(Fintype.card σ) + 2 * 0 = δ * √(Fintype.card σ)))
  have hfin : δ * √(Fintype.card σ) = δ * √((Fintype.card σ : ℝ) / Fintype.card σ₁) * √(Fintype.card σ₁) := by
    rw [mul_assoc, ← Real.sqrt_mul (div_nonneg (Nat.cast_nonneg _) hc0.le), div_mul_cancel₀ _ hc0.ne']
  rw [← hfin]
  have hQe : (fun i => Q (e.symm (Sum.inl i))) = Q₁ := funext fun i => by
    show Sum.elim Q₁ Q₀ (e (e.symm (Sum.inl i))) = Q₁ i
    rw [e.apply_symm_apply]; rfl
  refine w820569 (q₁ := fun i => q (e.symm (Sum.inl i))) hQe (fun i => J (e.symm (Sum.inl i))) J₁
    (fun i => ?_) (w821806 e y) w911673
  refine (hJK _).trans ?_
  exact congr_arg_heq K (e.apply_symm_apply (Sum.inl i))

end w920300.w648824
