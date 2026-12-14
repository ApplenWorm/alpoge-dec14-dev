module

public import P.M04396
public import P.M63696
public import P.M08298
public import P.M67785
public import P.M63204
public import P.M18884
public import P.M88786
public import P.M33401
public import P.M48861
public import P.M44968
public import P.M38826
public import P.M37323
public import P.M24752
public import P.M17583
public import P.M03106
public import P.M10356

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w949905

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w648824

variable {w : w883580.w178017} {sc : w816080} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
  [∀ α, NeZero (q α)]

private theorem w000126 (q' : σ → ℕ) [∀ α, NeZero (q' α)] :
    v527728 (fun d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => w961946 d.2 d.1) := by
  intro c
  have e : {a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) // w961946 a.2 a.1 = c} ≃ (∀ α, ZMod (q' α)) :=
    { toFun := fun a => a.1.1
      invFun := fun X => ⟨(X, fun α => c α - ((X α).val : ZMod (q α))), by
        funext α; simp [w961946]⟩
      left_inv := by
        rintro ⟨⟨X, A⟩, h⟩
        subst h
        ext α <;> simp [w961946]
      right_inv := fun X => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]

private theorem w296279 (q' : σ → ℕ) [∀ α, NeZero (q' α)] (y : w889322 w (∀ α, ZMod (q α))) :
    w690944 1 q' y = w889322.w883630 (v663963 _ (w000126 q') y)
      (v663963 Prod.snd w650351 (w889322.w780036 1)) := by
  unfold w690944 w889322.w883630 v663963 w889322.v663963 w889322.w780036
  congr

private theorem w323629 {Q₀ : σ → ℕ} [∀ α, NeZero (Q₀ α)] (q' : σ → ℕ) [∀ α, NeZero (q' α)] :
    v527728 (fun z : (∀ α, ZMod (Q₀ α)) × ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) =>
      fun α => (z.1 α, z.2.2 α)) := by
  intro c
  have e : {z : (∀ α, ZMod (Q₀ α)) × ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) //
      (fun α => (z.1 α, z.2.2 α)) = c} ≃ (∀ α, ZMod (q' α)) :=
    { toFun := fun z => z.1.2.1
      invFun := fun X => ⟨(fun α => (c α).1, (X, fun α => (c α).2)), by funext α; rfl⟩
      left_inv := by
        rintro ⟨⟨a, X, A⟩, h⟩
        subst h
        rfl
      right_inv := fun X => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  simp only [Fintype.card_prod, Fintype.card_pi, Finset.prod_mul_distrib]
  ring

private theorem w690739 (M m : ℕ) [NeZero M] [NeZero m] :
    v527728 (fun z : ZMod M × ZMod m => z.1 - ((z.2.val : ℕ) : ZMod M)) := by
  intro c
  have e : {z : ZMod M × ZMod m // z.1 - ((z.2.val : ℕ) : ZMod M) = c} ≃ ZMod m :=
    { toFun := fun z => z.1.2
      invFun := fun d => ⟨(c + ((d.val : ℕ) : ZMod M), d), by simp⟩
      left_inv := by
        rintro ⟨⟨x, d⟩, h⟩
        subst h
        simp
      right_inv := fun d => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]
  ring

private theorem w760019 {Q₀ : σ → ℕ} [∀ α, NeZero (Q₀ α)] {a : σ → ℕ → ℝ → ℝ≥0} (q' : σ → ℕ)
    [∀ α, NeZero (q' α)] (J₀ : ∀ α, w.w514595 sc (Q₀ α) (a α)) {τ₀ : ℝ} (w242663 : τ₀ ≤ 1 / 4) (w647906 : 0 ≤ τ₀)
    (w071167 : ∀ α, (q α : ℝ) ≤ τ₀ * Q₀ α) (w679150 : ∀ α, Real.log (q α) ≤ sc.T) :
    Le (fun (B : ∀ α, ZMod (Q₀ α)) (d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) =>
        fun α => B α - (((d.2 α).val : ℕ) : ZMod (Q₀ α)))
      (w889322.v361912 fun α => (J₀ α).tow223076.tow889322) (v663963 Prod.snd w650351 (w889322.w780036 1))
      (Fintype.card σ * (70 * sc.e + 40 * w176568 (2 * τ₀ + 2 * sc.τ) sc.T)) := by
  refine ⟨fun d => ?_, ?_⟩
  · exact (Equiv.subRight (fun α => (((d.2 α).val : ℕ) : ZMod (Q₀ α)))).bijective
  intro A V w030833
  have one : ∀ x : w.A.M.F, (1 : ℝ≥0) • x = x := fun x => by simp
  have hU : w369767 fun ω α => (A ω α, (V ω).2 α) := w369767.comp w030833 (w323629 (Q₀ := Q₀) (q := q) q')
  obtain ⟨hV1, -⟩ := w834876.1 hU
  have hX' : ∀ α, w369767 fun ω => A ω α - ((((V ω).2 α).val : ℕ) : ZMod (Q₀ α)) := fun α =>
    w369767.comp (hV1 α) (w690739 (Q₀ α) (q α))
  have hΔ : ∀ α, Real.log (Fintype.card (ZMod (q α))) ≤ sc.T := fun α => by
    rw [ZMod.card]; exact w679150 α
  have hκ : ∀ α (d : ZMod (q α)), |((-((d.val : ℕ) : ℤ) : ℤ) : ℝ)| ≤ τ₀ * Q₀ α := fun α d => by
    have hd : (d.val : ℝ) ≤ q α := by exact_mod_cast (ZMod.val_lt d).le
    push_cast
    rw [abs_neg, abs_of_nonneg (by positivity)]
    exact hd.trans (w071167 α)
  have hpr : ∀ α, v780494 (fun ω => A ω α - ((((V ω).2 α).val : ℕ) : ZMod (Q₀ α)) ≠
      v156606 (fun ω => A ω α) (fun ω => -((((V ω).2 α).val : ℕ) : ℤ)) ω) ≤ τ₀ :=
    fun α => (v724198.w206529 fun ω h => h (by simp [v156606, sub_eq_add_neg])).trans_le w647906
  have key := w.w847589 J₀ (fun α ω => A ω α) (fun α ω => A ω α - ((((V ω).2 α).val : ℕ) : ZMod (Q₀ α)))
    (fun α ω => (V ω).2 α) hΔ hU hX' (fun α d => -((d.val : ℕ) : ℤ)) w242663 hκ hpr
  rw [dist_comm]
  change dist (w.v377735 J₀ (fun α ω => A ω α - ((((V ω).2 α).val : ℕ) : ZMod (Q₀ α))) ⊞₂
      (1 : ℝ≥0) • w851296 w.A.tow058570 (fun ω α => (V ω).2 α))
    (w.v377735 J₀ (fun α ω => A ω α) ⊞₂ (1 : ℝ≥0) • w851296 w.A.tow058570 (fun ω α => (V ω).2 α)) ≤ _
  rw [one]
  exact key

private theorem add_comm' {Γ : Type} [Fintype Γ] (y p : w889322 w Γ) : add y p = add p y := by
  unfold add w889322.w883630
  congr 1
  funext X
  exact w903466.w661912 _ _

theorem w098298 {Q₀ : σ → ℕ} [∀ α, NeZero (Q₀ α)] {a : σ → ℕ → ℝ → ℝ≥0} (q' : σ → ℕ)
    [∀ α, NeZero (q' α)] (J₀ : ∀ α, w.w514595 sc (Q₀ α) (a α)) (y : w889322 w (∀ α, ZMod (q α))) {δ₁ τ₀ : ℝ}
    (w513829 : Le w961946 (w889322.v361912 fun α => (J₀ α).tow223076.tow889322) y δ₁) (w242663 : τ₀ ≤ 1 / 4) (w647906 : 0 ≤ τ₀)
    (w071167 : ∀ α, (q α : ℝ) ≤ τ₀ * Q₀ α) (w679150 : ∀ α, Real.log (q α) ≤ sc.T) :
    Le (fun (B : ∀ α, ZMod (Q₀ α)) (d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) =>
        fun α => w961946 B (w961946 d.2 d.1) α - (((d.2 α).val : ℕ) : ZMod (Q₀ α)))
      (w889322.v361912 fun α => (J₀ α).tow223076.tow889322) (w690944 1 q' y)
      (δ₁ + Fintype.card σ * (70 * sc.e + 40 * w176568 (2 * τ₀ + 2 * sc.τ) sc.T)) := by
  have h1 := v455543 (w854150 w513829 (w000126 q'))
    (v663963 Prod.snd w650351 (w889322.w780036 1))
  have h2 := v455543 (w760019 q' J₀ w242663 w647906 w071167 w679150)
    (v663963 _ (w000126 q') y)
  rw [add_comm'] at h2
  rw [w296279]
  exact w172352 h1 h2

open Classical in
private theorem w588917 {Γ Θ : Type} [Fintype Γ] [Fintype Θ] {f : Γ → Θ} (hf : v527728 f)
    (P : Θ → Prop) :
    (Finset.univ.filter fun x => P (f x)).card * Fintype.card Θ =
      (Finset.univ.filter P).card * Fintype.card Γ := by
  have h1 : (Finset.univ.filter fun x => P (f x)).card =
      ∑ c ∈ Finset.univ.filter P, (Finset.univ.filter fun x => f x = c).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ.filter P)]
    · refine Finset.sum_congr rfl fun c hc => ?_
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨h ▸ hc, h⟩
    · intro x hx
      simpa using hx
  have h2 : ∀ c, (Finset.univ.filter fun x => f x = c).card * Fintype.card Θ = Fintype.card Γ := by
    intro c
    have := hf c
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
  rw [h1, Finset.sum_mul, Finset.sum_congr rfl fun c _ => h2 c, Finset.sum_const, smul_eq_mul]

private theorem w327806 {Γ Δ Θ : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ] {f : Γ → Δ} {g : Δ → Θ}
    (hf : v527728 f) (hg : v527728 g) : v527728 (g ∘ f) := by
  classical
  intro c
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have a1 := w588917 hf (fun d => g d = c)
  have a2 := hg c
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at a2
  rcases Nat.eq_zero_or_pos (Fintype.card Δ) with h0 | hpos
  · have : IsEmpty Δ := Fintype.card_eq_zero_iff.1 h0
    have : IsEmpty Γ := ⟨fun x => isEmptyElim (f x)⟩
    simp [Fintype.card_eq_zero]
  · apply Nat.eq_of_mul_eq_mul_right hpos
    calc (Finset.univ.filter fun x => (g ∘ f) x = c).card * Fintype.card Θ * Fintype.card Δ
        = (Finset.univ.filter fun x => g (f x) = c).card * Fintype.card Δ * Fintype.card Θ := by
          simp only [Function.comp]; ring
      _ = (Finset.univ.filter fun d => g d = c).card * Fintype.card Θ * Fintype.card Γ := by
          rw [a1]; ring
      _ = Fintype.card Γ * Fintype.card Δ := by rw [a2]; ring

private theorem w407776 {Γ Δ Γ' Δ' : Type} [Fintype Γ] [Fintype Δ] [Fintype Γ'] [Fintype Δ']
    {f : Γ → Γ'} {g : Δ → Δ'} (hf : v527728 f) (hg : v527728 g) : v527728 (Prod.map f g) := by
  intro c
  have e : {x : Γ × Δ // Prod.map f g x = c} ≃ {a // f a = c.1} × {b // g b = c.2} :=
    { toFun := fun x => (⟨x.1.1, congrArg Prod.fst x.2⟩, ⟨x.1.2, congrArg Prod.snd x.2⟩)
      invFun := fun y => ⟨(y.1.1, y.2.1), by ext <;> simp [y.1.2, y.2.2]⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl }
  rw [Nat.card_congr e, Nat.card_prod, Fintype.card_prod, Fintype.card_prod]
  have := hf c.1; have := hg c.2
  calc Nat.card {a // f a = c.1} * Nat.card {b // g b = c.2} * (Fintype.card Γ' * Fintype.card Δ')
      = (Nat.card {a // f a = c.1} * Fintype.card Γ') * (Nat.card {b // g b = c.2} * Fintype.card Δ') := by ring
    _ = _ := by rw [hf c.1, hg c.2]

private theorem w823736 {Γ : σ → Type} [∀ α, Fintype (Γ α)] (α : σ) :
    v527728 (fun a : (∀ β, Γ β) => a α) := by
  intro c
  have e1 : {a : ∀ β, Γ β // a α = c} ≃ {q : Γ α × (∀ β : {β // β ≠ α}, Γ β) // q.1 = c} :=
    (Equiv.piSplitAt α Γ).subtypeEquiv fun a => Iff.rfl
  have e2 : {q : Γ α × (∀ β : {β // β ≠ α}, Γ β) // q.1 = c} ≃
      {x : Γ α // x = c} × (∀ β : {β // β ≠ α}, Γ β) :=
    Equiv.prodSubtypeFstEquivSubtypeProd (p := fun x : Γ α => x = c)
  rw [Nat.card_congr (e1.trans e2), Nat.card_prod, Nat.card_unique, one_mul, Nat.card_eq_fintype_card,
    Fintype.card_congr (Equiv.piSplitAt α Γ), Fintype.card_prod, mul_comm]

open Classical in
private theorem w043525 (n m : ℕ) [NeZero n] [NeZero m] (hnm : n ≤ m) :
    (Finset.univ.filter fun z : ZMod n × ZMod m => m ≤ z.2.val + z.1.val).card ≤ n * n := by
  have hsub : (Finset.univ.filter fun z : ZMod n × ZMod m => m ≤ z.2.val + z.1.val) ⊆
      (Finset.univ : Finset (ZMod n)) ×ˢ (Finset.univ.filter fun a : ZMod m => m - n ≤ a.val) := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hz ⊢
    have := ZMod.val_lt z.1
    omega
  refine (Finset.card_le_card hsub).trans ?_
  rw [Finset.card_product, Finset.card_univ, ZMod.card]
  refine Nat.mul_le_mul_left _ ?_
  have hinj : Set.InjOn (fun a : ZMod m => a.val - (m - n))
      (Finset.univ.filter fun a : ZMod m => m - n ≤ a.val : Finset (ZMod m)) := by
    intro a ha b hb hab
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
    simp only at hab
    exact ZMod.val_injective m (by omega)
  have := Finset.card_le_card_of_injOn (fun a : ZMod m => a.val - (m - n)) (t := Finset.range n)
    (fun a ha => by
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha
      simp only [Finset.coe_range, Set.mem_Iio]
      have := ZMod.val_lt a
      omega) hinj
  simpa using this

private theorem w745615 {c s n m N : ℝ} (hn : 0 < n) (hm : 0 < m) (h : c * (n * m) = s * N)
    (hs : s ≤ n * n) (hN : 0 ≤ N) : c ≤ n / m * N := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hm]
  have : n * (c * m) ≤ n * (n * N) := by nlinarith
  exact le_of_mul_le_mul_left this hn

omit [Fintype σ] [DecidableEq σ] [∀ α, NeZero (q α)] in
private theorem w692126 {Q₀ Q q' : σ → ℕ} [∀ α, NeZero (Q₀ α)] [∀ α, NeZero (Q α)] [∀ α, NeZero (q' α)]
    (W : ∀ α, ZMod (Q₀ α)) (b : ∀ α, ZMod (Q α)) (X : ∀ α, ZMod (q' α)) (A : ∀ α, ZMod (q α)) (α : σ)
    (h1 : (A α).val + (X α).val < q α) (h2 : (b α).val + (X α).val < Q α) :
    w961946 (w961946 W b) (w961946 A X) α - (((A α).val : ℕ) : ZMod (Q₀ α)) = w961946 W (w961946 b X) α := by
  have hX1 : (X α).val < q α := by omega
  have hX2 : (X α).val < Q α := by omega
  have e1 : (A α + (((X α).val : ℕ) : ZMod (q α))).val = (A α).val + (X α).val := by
    rw [ZMod.val_add_of_lt] <;> rw [ZMod.val_cast_of_lt hX1]; exact h1
  have e2 : (b α + (((X α).val : ℕ) : ZMod (Q α))).val = (b α).val + (X α).val := by
    rw [ZMod.val_add_of_lt] <;> rw [ZMod.val_cast_of_lt hX2]; exact h2
  simp only [w961946, e1, e2]
  push_cast
  ring

open Classical in
theorem w308131 {Q₀ Q q' : σ → ℕ} [∀ α, NeZero (Q₀ α)] [∀ α, NeZero (Q α)] [∀ α, NeZero (q' α)]
    {T : ℝ} (hT : 1 ≤ T) (hq : ∀ α, (q' α : ℝ) * T ^ 4 ≤ q α) (hQ : ∀ α, (q' α : ℝ) * T ^ 4 ≤ Q α) :
    ((Finset.univ.filter fun p : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α)) ×
        ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) =>
        (fun α => w961946 (w961946 p.1 p.2.1) (w961946 p.2.2.2 p.2.2.1) α -
          (((p.2.2.2 α).val : ℕ) : ZMod (Q₀ α))) ≠ w961946 p.1 (w961946 p.2.1 p.2.2.1)).card : ℝ) ≤
      2 * Fintype.card σ * (T ^ 4)⁻¹ * (Fintype.card (∀ α, ZMod (Q₀ α)) * Fintype.card (∀ α, ZMod (Q α)) *
        Fintype.card ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)))) := by
  set w256943 := (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α)) × ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)))
  set N : ℝ := Fintype.card (∀ α, ZMod (Q₀ α)) * Fintype.card (∀ α, ZMod (Q α)) *
    Fintype.card ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)))
  have hN : (Fintype.card w256943 : ℝ) = N := by
    simp only [w256943, N, Fintype.card_prod]; push_cast; ring
  let w247127 : σ → Finset w256943 := fun α => Finset.univ.filter fun p => q α ≤ (p.2.2.2 α).val + (p.2.2.1 α).val
  let w187560 : σ → Finset w256943 := fun α => Finset.univ.filter fun p => Q α ≤ (p.2.1 α).val + (p.2.2.1 α).val
  have hsub : (Finset.univ.filter fun p : w256943 =>
        (fun α => w961946 (w961946 p.1 p.2.1) (w961946 p.2.2.2 p.2.2.1) α -
          (((p.2.2.2 α).val : ℕ) : ZMod (Q₀ α))) ≠ w961946 p.1 (w961946 p.2.1 p.2.2.1)) ⊆
      Finset.univ.biUnion fun α => w247127 α ∪ w187560 α := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    by_contra hn
    apply hp
    funext α
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, w247127, w187560,
      Finset.mem_filter, not_exists, not_or, not_le] at hn
    exact w692126 p.1 p.2.1 p.2.2.1 p.2.2.2 α (hn α).1 (hn α).2
  have w595136 : 0 ≤ N := by positivity
  have w985840 : ∀ α, q' α ≤ q α := fun α => by
    have h := hq α
    have : (q' α : ℝ) ≤ q α := le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hT)) h
    exact_mod_cast this
  have w071167 : ∀ α, q' α ≤ Q α := fun α => by
    have h := hQ α
    have : (q' α : ℝ) ≤ Q α := le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hT)) h
    exact_mod_cast this
  have hw1 : ∀ α, ((w247127 α).card : ℝ) ≤ (q' α / q α) * N := by
    intro α
    have hb : v527728 (Prod.map (fun a : ∀ β, ZMod (q' β) => a α) (fun a : ∀ β, ZMod (q β) => a α) ∘
        (Prod.snd ∘ Prod.snd : w256943 → (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)))) :=
      w327806 (w327806 w650351 w650351)
        (w407776 (w823736 α) (w823736 α))
    have hc := w588917 hb (fun z : ZMod (q' α) × ZMod (q α) => q α ≤ z.2.val + z.1.val)
    have hw := w043525 (q' α) (q α) (w985840 α)
    have w009678 : ((w247127 α).card : ℝ) * ((q' α : ℝ) * q α) =
        ((Finset.univ.filter fun z : ZMod (q' α) × ZMod (q α) => q α ≤ z.2.val + z.1.val).card : ℝ) * N := by
      rw [← hN]
      have := congrArg (Nat.cast : ℕ → ℝ) hc
      simp only [Fintype.card_prod, ZMod.card] at this
      push_cast at this
      try simp only [Function.comp] at this
      convert this using 4 <;> (ext; simp [w247127])
    exact w745615 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _))
      (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)) w009678 (by exact_mod_cast hw) w595136
  have w503105 : ∀ α, ((w187560 α).card : ℝ) ≤ (q' α / Q α) * N := by
    intro α
    have hb : v527728 (fun p : w256943 => (p.2.2.1 α, p.2.1 α)) := by
      have h1 : v527728 (Prod.map (id : (∀ β, ZMod (Q β)) → _) (Prod.fst :
          (∀ β, ZMod (q' β)) × (∀ β, ZMod (q β)) → _)) :=
        w407776 (v477383.w546029 (Equiv.refl _)) w668252
      have h2 := w327806 (w327806 (w650351 (Φ := ∀ β, ZMod (Q₀ β))) h1)
        (v477383.w546029 (Equiv.prodComm (∀ β, ZMod (Q β)) (∀ β, ZMod (q' β))))
      exact w327806 h2 (w407776 (w823736 (Γ := fun β => ZMod (q' β)) α)
        (w823736 (Γ := fun β => ZMod (Q β)) α))
    have hc := w588917 hb (fun z : ZMod (q' α) × ZMod (Q α) => Q α ≤ z.2.val + z.1.val)
    have hw := w043525 (q' α) (Q α) (w071167 α)
    have w009678 : ((w187560 α).card : ℝ) * ((q' α : ℝ) * Q α) =
        ((Finset.univ.filter fun z : ZMod (q' α) × ZMod (Q α) => Q α ≤ z.2.val + z.1.val).card : ℝ) * N := by
      rw [← hN]
      have := congrArg (Nat.cast : ℕ → ℝ) hc
      simp only [Fintype.card_prod, ZMod.card] at this
      push_cast at this
      try simp only [Function.comp] at this
      convert this using 4
      ext; simp
    exact w745615 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _))
      (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)) w009678 (by exact_mod_cast hw) w595136
  have w216720 : (0 : ℝ) < T ^ 4 := by positivity
  have hr : ∀ α, (q' α : ℝ) / q α + q' α / Q α ≤ 2 * (T ^ 4)⁻¹ := by
    intro α
    have h1 : (q' α : ℝ) / q α ≤ (T ^ 4)⁻¹ := by
      rw [div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)), ← div_eq_inv_mul,
        le_div_iff₀ w216720]
      exact hq α
    have h2 : (q' α : ℝ) / Q α ≤ (T ^ 4)⁻¹ := by
      rw [div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)), ← div_eq_inv_mul,
        le_div_iff₀ w216720]
      exact hQ α
    linarith
  calc _ ≤ ((Finset.univ.biUnion fun α => w247127 α ∪ w187560 α).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ α, ((w247127 α).card + (w187560 α).card : ℝ) := by
        exact_mod_cast (Finset.card_biUnion_le).trans
          (Finset.sum_le_sum fun α _ => Finset.card_union_le _ _)
    _ ≤ ∑ α : σ, (2 * (T ^ 4)⁻¹ * N) := by
        refine Finset.sum_le_sum fun α _ => ?_
        have := hr α
        nlinarith [hw1 α, w503105 α]
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end w920300.w949905
