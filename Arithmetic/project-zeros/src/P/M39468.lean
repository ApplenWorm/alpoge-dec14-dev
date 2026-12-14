module

public import P.M04396
public import P.M08298
public import P.M67785
public import P.M18884
public import P.M63919
public import P.M62115
public import P.M10674

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w065464

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w648824 w920300.w949905

variable {w : w883580.w178017} {sc : w816080} {σ : Type} [Fintype σ] [DecidableEq σ]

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


omit [Fintype σ] [DecidableEq σ] in
private theorem w355896 {Q₀ Q q q' : σ → ℕ} [∀ α, NeZero (Q₀ α)] [∀ α, NeZero (Q α)]
    [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]
    (B : ∀ α, ZMod (Q₀ α)) (B' : ∀ α, ZMod (Q α)) (Z : ∀ α, ZMod (q α)) (X : ∀ α, ZMod (q' α)) (α : σ)
    (h1 : (Z α).val + (X α).val < q α) (h2 : (B' α).val + (X α).val < Q α) :
    w961946 (w961946 B B') (w961946 Z X) α = w961946 (w961946 B Z) (w961946 B' X) α := by
  have hX1 : (X α).val < q α := by omega
  have hX2 : (X α).val < Q α := by omega
  have e1 : (Z α + (((X α).val : ℕ) : ZMod (q α))).val = (Z α).val + (X α).val := by
    rw [ZMod.val_add_of_lt] <;> rw [ZMod.val_cast_of_lt hX1]; exact h1
  have e2 : (B' α + (((X α).val : ℕ) : ZMod (Q α))).val = (B' α).val + (X α).val := by
    rw [ZMod.val_add_of_lt] <;> rw [ZMod.val_cast_of_lt hX2]; exact h2
  simp only [w961946, e1, e2]
  push_cast
  ring

open Classical in
theorem w551930 {Q₀ Q q q' : σ → ℕ} [∀ α, NeZero (Q₀ α)] [∀ α, NeZero (Q α)]
    [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]
    {T : ℝ} (hT : 1 ≤ T) (hq : ∀ α, (q' α : ℝ) * T ^ 4 ≤ q α) (hQ : ∀ α, (q' α : ℝ) * T ^ 4 ≤ Q α) :
    ((Finset.univ.filter fun p : Unit × ((∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α))) ×
        ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) =>
        w961946 (w961946 p.2.1.1 p.2.1.2) (w961946 p.2.2.1 p.2.2.2) ≠
          w961946 (w961946 p.2.1.1 p.2.2.1) (w961946 p.2.1.2 p.2.2.2)).card : ℝ) ≤
      2 * Fintype.card σ * (T ^ 4)⁻¹ * (Fintype.card Unit *
        Fintype.card ((∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α))) *
        Fintype.card ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)))) := by
  set Ω := Unit × ((∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α))) × ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)))
  set N : ℝ := Fintype.card Unit * Fintype.card ((∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α))) *
    Fintype.card ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)))
  have hN : (Fintype.card Ω : ℝ) = N := by
    simp only [Ω, N, Fintype.card_prod]; push_cast; ring
  let w247127 : σ → Finset Ω := fun α => Finset.univ.filter fun p => q α ≤ (p.2.2.1 α).val + (p.2.2.2 α).val
  let w187560 : σ → Finset Ω := fun α => Finset.univ.filter fun p => Q α ≤ (p.2.1.2 α).val + (p.2.2.2 α).val
  have hsub : (Finset.univ.filter fun p : Ω =>
        w961946 (w961946 p.2.1.1 p.2.1.2) (w961946 p.2.2.1 p.2.2.2) ≠
          w961946 (w961946 p.2.1.1 p.2.2.1) (w961946 p.2.1.2 p.2.2.2)) ⊆
      Finset.univ.biUnion fun α => w247127 α ∪ w187560 α := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    by_contra hn
    apply hp
    funext α
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, w247127, w187560,
      Finset.mem_filter, not_exists, not_or, not_le] at hn
    exact w355896 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2 α (hn α).1 (hn α).2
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
    let f : Ω → ZMod (q' α) × ZMod (q α) := fun p => (p.2.2.2 α, p.2.2.1 α)
    have hb : v527728 f :=
      w327806 (w327806 (w327806 (w650351 (Φ := Unit)) w650351)
        (v477383.w546029 (Equiv.prodComm (∀ β, ZMod (q β)) (∀ β, ZMod (q' β)))))
        (w407776 (w823736 (Γ := fun β => ZMod (q' β)) α)
          (w823736 (Γ := fun β => ZMod (q β)) α))
    have hc := w588917 hb (fun z : ZMod (q' α) × ZMod (q α) => q α ≤ z.2.val + z.1.val)
    have hw := w043525 (q' α) (q α) (w985840 α)
    have w009678 : ((w247127 α).card : ℝ) * ((q' α : ℝ) * q α) =
        ((Finset.univ.filter fun z : ZMod (q' α) × ZMod (q α) => q α ≤ z.2.val + z.1.val).card : ℝ) * N := by
      rw [← hN]
      have := congrArg (Nat.cast : ℕ → ℝ) hc
      rw [Fintype.card_prod, ZMod.card, ZMod.card] at this
      push_cast at this
      convert this using 4 <;> first | rfl | (ext p; simp [w247127, f])
    exact w745615 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _))
      (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)) w009678 (by exact_mod_cast hw) w595136
  have w503105 : ∀ α, ((w187560 α).card : ℝ) ≤ (q' α / Q α) * N := by
    intro α
    let f : Ω → ZMod (q' α) × ZMod (Q α) := fun p => (p.2.2.2 α, p.2.1.2 α)
    have hb : v527728 f :=
      w327806 (w327806 (w327806 (w650351 (Φ := Unit))
          (w407776 (w650351 (Φ := ∀ β, ZMod (Q₀ β))) (w650351 (Φ := ∀ β, ZMod (q β)))))
        (v477383.w546029 (Equiv.prodComm (∀ β, ZMod (Q β)) (∀ β, ZMod (q' β)))))
        (w407776 (w823736 (Γ := fun β => ZMod (q' β)) α)
          (w823736 (Γ := fun β => ZMod (Q β)) α))
    have hc := w588917 hb (fun z : ZMod (q' α) × ZMod (Q α) => Q α ≤ z.2.val + z.1.val)
    have hw := w043525 (q' α) (Q α) (w071167 α)
    have w009678 : ((w187560 α).card : ℝ) * ((q' α : ℝ) * Q α) =
        ((Finset.univ.filter fun z : ZMod (q' α) × ZMod (Q α) => Q α ≤ z.2.val + z.1.val).card : ℝ) * N := by
      rw [← hN]
      have := congrArg (Nat.cast : ℕ → ℝ) hc
      rw [Fintype.card_prod, ZMod.card, ZMod.card] at this
      push_cast at this
      convert this using 4 <;> first | rfl | (ext p; simp [w187560, f])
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

private theorem w627946 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ}
    {ξ w005195 : w889322 w Γ} {y y' : w889322 w Δ} {δ : ℝ} (h : Le act ξ y δ)
    (hξ : ∀ A, ξ.Y A = w005195.Y A) (hy : ∀ X, y.Y X = y'.Y X) : Le act w005195 y' δ := by
  refine ⟨h.1, fun A X w611673 => ?_⟩
  rw [← hξ, ← hξ, ← hy]
  exact h.2 A X w611673

private theorem w555163 {Γ Δ Θ w223361 : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ] [Fintype w223361]
    {act : Γ → Δ → Γ} {ξ : w889322 w Γ} {y : w889322 w Δ} {δ : ℝ} (h : Le act ξ y δ) (ρ : ℝ≥0) (φ : Γ → Θ)
    (ψ : Δ → w223361) (b : w223361 → Θ → Θ) (hb : ∀ e, Function.Injective (b e))
    (hφ : ∀ a d, φ (act a d) = b (ψ d) (φ a)) : Le act (w062687 ρ φ ξ) (w062687 ρ ψ y) δ := by
  have h' := v637389 h (w461069 h.1 ρ φ ψ b hb hφ)
  rw [add_zero] at h'
  refine w627946 h' (fun A => ?_) (fun X => ?_)
  · show ξ.Y A ⊞₂ ((0 : w.A.M.F) ⊞₂ _) = _
    rw [w305512]
    rfl
  · show y.Y X ⊞₂ ((0 : w.A.M.F) ⊞₂ _) = _
    rw [w305512]
    rfl

omit [Fintype σ] [DecidableEq σ] in
private theorem w401008 {Q q : σ → ℕ} (d : ∀ α, ZMod (q α)) :
    Function.Injective fun a : ∀ α, ZMod (Q α) => w961946 a d := by
  intro a a' h
  funext α
  have h' := congrFun h α
  simp only [w961946] at h'
  exact add_right_cancel h'

omit [DecidableEq σ] in
private theorem w126060 {Q q : σ → ℕ} [∀ α, NeZero (Q α)] (d : ∀ α, ZMod (q α)) :
    Function.Bijective fun a : ∀ α, ZMod (Q α) => w961946 a d := by
  rw [← Finite.injective_iff_bijective]
  exact w401008 d

omit [DecidableEq σ] in
private theorem w621949 {Q₀ Q q q' : σ → ℕ} [∀ α, NeZero (Q₀ α)] [∀ α, NeZero (Q α)]
    (d : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) :
    Function.Bijective fun p : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α)) =>
      (w961946 p.1 d.1, w961946 p.2 d.2) := by
  rw [← Finite.injective_iff_bijective]
  intro p p' h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext (w401008 d.1 h.1) (w401008 d.2 h.2)

theorem w360894 (hT : w841544 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    {q Q₀ Q' q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q₀ α)] [∀ α, NeZero (Q' α)]
    [∀ α, NeZero (q' α)] {a : σ → ℕ → ℝ → ℝ≥0} (w869645 : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (J₀ : ∀ α, w.w514595 sc (Q₀ α) (a α)) (y : w889322 w (∀ α, ZMod (q α))) {δ₁ S : ℝ}
    (hS : ∑ α, Real.log (Q₀ α) ≤ S) (hτ1 : 2 * Fintype.card σ * (sc.T ^ 4)⁻¹ ≤ 1)
    (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) (hQ : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ Q' α) (θ : ℝ≥0)
    (w513829 : Le w961946 (w889322.v361912 fun α => (J₀ α).tow223076.tow889322) y δ₁) :
    Le w961946 (w792382 θ Q' (w889322.v361912 fun α => (J₀ α).tow223076.tow889322)) (w792382 θ q' y)
      (δ₁ + Fintype.card σ * sc.T ^ (-10 : ℝ) +
        100 * Fintype.card σ * √sc.T * w001460 (2 * Fintype.card σ * (sc.T ^ 4)⁻¹) S) := by
  classical
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have h1 := w854150 w513829 (w729184 (Q₀ := q) (Q := q'))
  have hj : v527728 (fun p : Unit × ((∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q' α))) => w961946 p.2.1 p.2.2) :=
    w327806 (w650351 (Φ := Unit)) (w729184 (Q₀ := Q₀) (Q := Q'))
  have hn : w623087 (w062687 1 Prod.fst (v663963 _ hj (w889322.v361912 fun α => (J₀ α).tow223076.tow889322)))
      (w062687 1 Prod.fst (v663963 Prod.snd w650351
        (v663963 _ (w729184 (Q₀ := Q₀) (Q := Q')) (w889322.v361912 fun α => (J₀ α).tow223076.tow889322)))) 0 :=
    fun X _ => (dist_self _).le
  have hc := w551930 (Q₀ := Q₀) (Q := Q') (q := q) (q' := q') w857782 hq hQ
  have h2 := v477383.w975252 (act' := fun (p : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q' α)))
      (d : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) => (w961946 p.1 d.1, w961946 p.2 d.2))
    w621949 hj 1 hn (w947750 hT hσ w869645 J₀ hS) (by positivity) hτ1
    (by convert hc using 4) h1
  have h3 := w555163 h2 θ Prod.snd Prod.snd (fun e x => w961946 x e) (fun e => w401008 e)
    (fun _ _ => rfl)
  have h4 := w555163 h3 2 Prod.fst Prod.fst (fun e x => w961946 x e) (fun e => w401008 e)
    (fun _ _ => rfl)
  have h5 := w555163 h4 2 Prod.snd Prod.snd (fun e x => w961946 x e) (fun e => w401008 e)
    (fun _ _ => rfl)
  have w911673 := w920738 h5 2
  have h7 := w452072 (w643525 := w961946) (fun d => w126060 d) (fun _ _ => rfl) w911673
  refine w879698 (w627946 h7 (fun A => rfl) (fun X => rfl)) (le_of_eq ?_)
  ring

end w920300.w065464
