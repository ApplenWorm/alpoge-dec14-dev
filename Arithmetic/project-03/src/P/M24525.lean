module
public import P.M35508
public import P.M01369
public import P.M39248
public import P.M61609
public import P.M76085

@[expose] public section

noncomputable section

namespace w439130.w250134
open w439130.V.w618655

structure v088177.w841495 (σ : v088177) (n : ℕ) : Prop where
  w236986 : σ.g ≤ n
  w961102 : Nat.card σ.Γ ≤ n
  sections : Nat.card σ.w380327 ≤ n
  weight : ∀ t, σ.wt t ≤ n

structure w609803.w841495 {σ : v088177} (β : w609803 σ) (n : ℕ) : Prop where
  values : β.r ≤ n
  degree : β.d ≤ n
  eta : β.m ≤ n
  w096180 : β.M ≤ n

structure w119141.w841495 (s : w119141) (n : ℕ) : Prop where
  model : s.σ.w841495 n
  branch : s.β.w841495 n

structure w972627.w841495 {s : w119141} {φ : Type} (c : w972627 s φ) (n : ℕ) : Prop where
  w049599 : c.A ≤ n
  index : ∀ f l, c.index f l ≤ n

structure w695717.w841495 {s : w119141} {ψ φ : Type} (c : w695717 s ψ φ) (n : ℕ) : Prop where
  w049599 : c.A ≤ n
  power : c.power ≤ n
  raise : ∀ f k l, c.raise f k l ≤ n
  lower : ∀ f k l, c.lower f k l ≤ n

variable {m n : ℕ}

theorem v088177.w841495.mono {σ : v088177} (h : σ.w841495 m) (hm : m ≤ n) : σ.w841495 n :=
  ⟨h.w236986.trans hm, h.w961102.trans hm, h.sections.trans hm, fun t => (h.weight t).trans hm⟩

theorem w609803.w841495.mono {σ : v088177} {β : w609803 σ} (h : β.w841495 m) (hm : m ≤ n) : β.w841495 n :=
  ⟨h.values.trans hm, h.degree.trans hm, h.eta.trans hm, h.w096180.trans hm⟩

theorem w119141.w841495.mono {s : w119141} (h : s.w841495 m) (hm : m ≤ n) : s.w841495 n :=
  ⟨h.model.mono hm, h.branch.mono hm⟩

theorem w972627.w841495.mono {s : w119141} {φ : Type} {c : w972627 s φ} (h : c.w841495 m) (hm : m ≤ n) :
    c.w841495 n :=
  ⟨h.w049599.trans hm, fun f l => (h.index f l).trans hm⟩

theorem w695717.w841495.mono {s : w119141} {ψ φ : Type} {c : w695717 s ψ φ} (h : c.w841495 m) (hm : m ≤ n) :
    c.w841495 n :=
  ⟨h.w049599.trans hm, h.power.trans hm, fun f k l => (h.raise f k l).trans hm, fun f k l => (h.lower f k l).trans hm⟩

private abbrev w624122 (σ : v088177) : Type :=
  (σ.Γ × v126896 σ.w095456) ⊕ (σ.Γ × Σ s : σ.w380327, v126896 (σ.wt s * σ.w095456 ^ 2)) ⊕
    (σ.Γ × v126896 (σ.w095456 + 8)) ⊕ (Fin 2 × Fin 3 × Fin 2 × v126896 (3 * σ.w095456 + 1)) ⊕
    (σ.Γ × (Fin (σ.w095456 + 1) × Fin (σ.w095456 - 1)) × v126896 (4 * σ.w095456)) ⊕
    (σ.Γ × v126896 (4 * σ.w095456 ^ 3))

private def w033334 {σ : v088177} : σ.w420227 → w624122 σ
  | .eqn c q => .inl (c, q)
  | .num c s q => .inr (.inl (c, ⟨s, q⟩))
  | .unit c q => .inr (.inr (.inl (c, q)))
  | .cover b j b' q => .inr (.inr (.inr (.inl (b, j, b', q))))
  | .irred c a q => .inr (.inr (.inr (.inr (.inl (c, a, q)))))
  | .nonzero c q => .inr (.inr (.inr (.inr (.inr (c, q)))))

private theorem w772166 {σ : v088177} : Function.Injective (w033334 (σ := σ)) := by
  intro x y hxy
  cases x <;> cases y <;> simp_all [w033334]

private def w535757 {σ : v088177} {β : w609803 σ} : β.w204133 → Fin β.d ⊕ Fin β.r ⊕ Fin β.r × Fin β.r
  | .coeff j => .inl j
  | .value k => .inr (.inl k)
  | .inverse k l => .inr (.inr (k, l))

private theorem w742208 {σ : v088177} {β : w609803 σ} :
    Function.Injective (w535757 (β := β)) := by
  intro x y hxy
  cases x <;> cases y <;> simp_all [w535757]

variable {G : ℕ → ℕ} (hG : w767388 G) {i b : ℕ}
include hG

section w541206
variable {g d k : ℕ} (hg : g ≤ G^[i] b)
include hg

theorem w462098 : 8 * g - 8 ≤ G^[i + 3] b :=
  hG.v796781 (hG.v904578 (hG.v764192 (i := i) (by norm_num)) (hG.up hg (by omega)))

theorem w887445 : w256659 g ≤ G^[i + 5] b := by
  have w431311 : (8 * g - 8) ^ 4 ≤ G^[i + 4] b :=
    hG.v049081 (w462098 hG hg) (hG.v764192 (i := i + 1) (by norm_num))
  show 8 * (8 * g - 8) ^ 4 ≤ G^[i + 5] b
  exact hG.v904578 (hG.v764192 (i := i + 2) (by norm_num)) w431311

theorem w477150 (hd : d ≤ G^[i] b) : w738265 g d ≤ G^[i + 4] b := by
  have h₁ : d + 1 ≤ G^[i + 3] b := hG.up (hG.v749740 hd) (by omega)
  have h₇ : 7 * (g - 1) ≤ G^[i + 3] b :=
    hG.v904578 (hG.v764192 (i := i) (by norm_num)) (hG.v796781 (hG.up hg (by omega)))
  show (d + 1) * (7 * (g - 1)) ≤ G^[i + 4] b
  exact hG.v904578 h₁ h₇

theorem w182919 (hd : d ≤ G^[i] b) : Nat.card (w566519 g d) ≤ G^[i + 8] b := by
  have hF : Nat.card (Fin (w738265 g d)) ≤ G^[i + 6] b :=
    hG.w623132 (hG.up (w477150 hG hg hd) (by omega))
  have hS : Nat.card (Fin (w256659 g + 1)) ≤ G^[i + 6] b := hG.w623132 (hG.v749740 (w887445 hG hg))
  have h₃ : Nat.card (Fin 3) ≤ G^[i + 7] b := hG.w623132 (hG.v764192 (i := i + 5) (by norm_num))
  exact hG.w118296 h₃ (hG.w118296 hF hS)

theorem w953198 (hk : k ≤ G^[i] b) : w406514 g k ≤ G^[i + 4] b := by
  have h₂ : 2 * k ≤ G^[i + 3] b := hG.v904578 (hG.v764192 (i := i) (by norm_num)) (hG.up hk (by omega))
  show (2 * k - 1) * (g - 1) ≤ G^[i + 4] b
  exact hG.v904578 (hG.v796781 h₂) (hG.v796781 (hG.up hg (by omega)))

private theorem w625732 : 8 * (8 * g - 8) + 2 ≤ G^[i + 5] b :=
  hG.v707039 (hG.v904578 (hG.v764192 (i := i + 1) (by norm_num)) (w462098 hG hg))
    (hG.v764192 (i := i + 2) (by norm_num))

theorem w112956 (k : v413650 g) : k.1 ≤ G^[i + 5] b :=
  (Finset.mem_Icc.1 k.2).2.trans (w625732 hG hg)

theorem w439537 : Nat.card (v413650 g) ≤ G^[i + 6] b := by
  rw [Nat.card_eq_finsetCard, Nat.card_Icc]
  exact (Nat.sub_le _ _).trans (hG.v749740 (w625732 hG hg))

theorem w846311 : Nat.card (w962455 g) ≤ G^[i + 10] b :=
  hG.w968438 (hG.up (w439537 hG hg) (by omega)) fun k =>
    hG.w623132 (w953198 hG (i := i + 5) (hG.up hg (by omega)) (w112956 hG hg k))

theorem w611590 : Nat.card (w852238 g) ≤ G^[i + 11] b :=
  hG.w311220 (w846311 hG hg) (hG.w986400 (i := i + 9))

end w541206

namespace v088177.w841495
variable {σ : v088177} (h : σ.w841495 (G^[i] b))
include h

theorem w292778 : σ.w095456 ≤ G^[i + 3] b := w462098 hG h.w236986

theorem w963786 (t : σ.w380327) : σ.wt t * σ.w095456 ^ 2 ≤ G^[i + 5] b :=
  hG.v904578 (hG.up (h.weight t) (by omega)) (hG.v049081 (h.w292778 hG) (hG.v764192 (i := i + 1) (by norm_num)))

theorem w994512 : Nat.card σ.w420227 ≤ G^[i + 16] b := by
  have hp := h.w292778 hG
  have hΓ : Nat.card σ.Γ ≤ G^[i + 10] b := hG.up h.w961102 (by omega)
  have hT : ∀ {d j : ℕ}, d ≤ G^[j] b → j + 2 ≤ i + 10 → Nat.card (v126896 d) ≤ G^[i + 10] b :=
    fun hd hj => hG.up (hG.w162816 hd) hj
  have hA : Nat.card (σ.Γ × v126896 σ.w095456) ≤ G^[i + 11] b := hG.w375862 hΓ (hT hp (by omega))
  have w123472 : Nat.card σ.w380327 ≤ G^[i + 9] b := hG.up h.sections (by omega)
  have hB : Nat.card (σ.Γ × Σ s : σ.w380327, v126896 (σ.wt s * σ.w095456 ^ 2)) ≤ G^[i + 11] b :=
    hG.w375862 hΓ (hG.w968438 w123472 fun t => hG.up (hG.w162816 (h.w963786 hG t)) (by omega))
  have hC : Nat.card (σ.Γ × v126896 (σ.w095456 + 8)) ≤ G^[i + 11] b :=
    hG.w375862 hΓ (hT (hG.v707039 hp (hG.v764192 (i := i + 1) (by norm_num))) (by omega))
  have hD : Nat.card (Fin 2 × Fin 3 × Fin 2 × v126896 (3 * σ.w095456 + 1)) ≤ G^[i + 11] b := by
    have h3 : 3 * σ.w095456 + 1 ≤ G^[i + 5] b :=
      hG.v749740 (hG.v904578 (hG.v764192 (i := i + 1) (by norm_num)) hp)
    have hn : ∀ {n : ℕ}, n ≤ 3 → Nat.card (Fin n) ≤ G^[i + 8] b :=
      fun hn => hG.w623132 (hG.v764192 (i := i + 6) (by omega))
    have w828013 : Nat.card (v126896 (3 * σ.w095456 + 1)) ≤ G^[i + 8] b := hG.up (hG.w162816 h3) (by omega)
    have h₁ : Nat.card (Fin 2 × v126896 (3 * σ.w095456 + 1)) ≤ G^[i + 9] b := hG.w375862 (hn (by norm_num)) w828013
    have h₂ : Nat.card (Fin 3 × Fin 2 × v126896 (3 * σ.w095456 + 1)) ≤ G^[i + 10] b :=
      hG.w375862 (hG.up (hn (n := 3) le_rfl) (by omega)) h₁
    exact hG.w375862 (hG.up (hn (n := 2) (by norm_num)) (by omega)) h₂
  have hE : Nat.card (σ.Γ × (Fin (σ.w095456 + 1) × Fin (σ.w095456 - 1)) × v126896 (4 * σ.w095456)) ≤
      G^[i + 11] b := by
    have h4 : 4 * σ.w095456 ≤ G^[i + 4] b := hG.v904578 (hG.v764192 (i := i + 1) (by norm_num)) hp
    have hp₁ : Nat.card (Fin (σ.w095456 + 1)) ≤ G^[i + 4] b := hG.w623132 (hG.v749740 hp)
    have hp₂ : Nat.card (Fin (σ.w095456 - 1)) ≤ G^[i + 4] b := hG.w623132 (hG.up (hG.v796781 hp) (by omega))
    have w046396 : Nat.card (Fin (σ.w095456 + 1) × Fin (σ.w095456 - 1)) ≤ G^[i + 9] b :=
      hG.up (hG.w375862 hp₁ hp₂) (by omega)
    have w216720 : Nat.card (v126896 (4 * σ.w095456)) ≤ G^[i + 9] b := hG.up (hG.w162816 h4) (by omega)
    have h₁ : Nat.card ((Fin (σ.w095456 + 1) × Fin (σ.w095456 - 1)) × v126896 (4 * σ.w095456)) ≤ G^[i + 10] b :=
      hG.w375862 w046396 w216720
    exact hG.w375862 hΓ h₁
  have hF : Nat.card (σ.Γ × v126896 (4 * σ.w095456 ^ 3)) ≤ G^[i + 11] b := by
    have w954857 : 4 * σ.w095456 ^ 3 ≤ G^[i + 5] b :=
      hG.v904578 (hG.v764192 (i := i + 2) (by norm_num)) (hG.v049081 hp (hG.v764192 (i := i + 1) (by norm_num)))
    exact hG.w375862 hΓ (hT w954857 (by omega))
  have hsum : Nat.card (w624122 σ) ≤ G^[i + 16] b :=
    hG.w311220 (hG.up hA (by omega)) (hG.w311220 (hG.up hB (by omega)) (hG.w311220 (hG.up hC (by omega))
      (hG.w311220 (hG.up hD (by omega)) (hG.w311220 hE hF))))
  exact hG.v996725 w772166 hsum

end v088177.w841495

theorem w609803.w841495.w935283 {σ : v088177} {β : w609803 σ} (h : β.w841495 (G^[i] b)) :
    Nat.card β.w204133 ≤ G^[i + 3] b := by
  have hd : Nat.card (Fin β.d) ≤ G^[i + 2] b := hG.w623132 (hG.up h.degree (by omega))
  have hr : Nat.card (Fin β.r) ≤ G^[i] b := hG.w623132 h.values
  have w227885 : Nat.card (Fin β.r ⊕ Fin β.r × Fin β.r) ≤ G^[i + 2] b :=
    hG.w311220 (hG.up hr (by omega)) (hG.w375862 hr hr)
  exact hG.v996725 w742208 (hG.w311220 hd w227885)

namespace w119141.w841495
variable {s : w119141} (h : s.w841495 (G^[i] b))
include h

theorem w880978 : s.w252263 ≤ G^[i + 5] b :=
  hG.v749740 (hG.v904578 (h.model.w292778 hG) (hG.up h.branch.degree (by omega)))

theorem w365779 (η : s.w114624) : s.w044206 η ≤ G^[i + 1] b := by
  cases η with
  | inl c => exact hG.v207317
  | inr v => exact hG.up h.branch.degree (by omega)

theorem w171567 (c : w852238 s.σ.g) : s.w382562 c ≤ G^[i + 5] b := by
  cases c with
  | inl k => exact w112956 hG h.model.w236986 k.1
  | inr _ => exact Nat.zero_le _

theorem w124628 : Nat.card (v189202 (Fin s.β.r)) ≤ G^[i + 3] b := by
  have hr : Nat.card (Fin s.β.r) ≤ G^[i] b := hG.w623132 h.branch.values
  exact hG.up (hG.v032767 _ (hG.w375862 (hG.w522212 hr) (hG.w375862 hr hr)))
    (by omega)

theorem w849248 : Nat.card (w483981 (Fin s.β.r)) ≤ G^[i + 3] b := by
  have hr : Nat.card (Fin s.β.r) ≤ G^[i] b := hG.w623132 h.branch.values
  exact hG.w375862 (hG.up hr (by omega)) (hG.w375862 (hG.up hr (by omega)) (hG.w375862 hr hr))

theorem w895229 : Nat.card s.w114624 ≤ G^[i + 4] b :=
  hG.w311220 (hG.up h.model.w961102 (by omega)) (h.w124628 hG)

theorem w537088 : Nat.card (w852238 s.σ.g → Fin s.w252263) ≤ G^[i + 12] b :=
  hG.w118296 (w611590 hG h.model.w236986) (hG.w623132 (hG.up (h.w880978 hG) (by omega)))

theorem w807328 : s.w441915 ≤ G^[i + 5] b :=
  hG.v904578 (hG.v764192 (i := i + 2) (by norm_num))
    (hG.v049081 (h.model.w292778 hG) (hG.v764192 (i := i + 1) (by norm_num)))

private theorem w396653 : s.w682452 ≤ G^[i + 5] b :=
  hG.v707039 (hG.v049081 (h.model.w292778 hG) (hG.v764192 (i := i + 1) (by norm_num)))
    (hG.up h.branch.values (by omega))

theorem w432669 : s.w682452 ≤ G^[i + 12] b := hG.up (h.w396653 hG) (by omega)

theorem w976896 : s.w387067 ≤ G^[i + 20] b := by
  have hF : Fintype.card (w852238 s.σ.g) ≤ G^[i + 11] b := by
    rw [← Nat.card_eq_fintype_card]; exact w611590 hG h.model.w236986
  have hT : s.w252263 ≤ G^[i + 11] b := hG.up (h.w880978 hG) (by omega)
  have w376869 : 8 * s.σ.w095456 + 2 ≤ G^[i + 5] b :=
    hG.v707039 (hG.v904578 (hG.v764192 (i := i + 1) (by norm_num)) (h.model.w292778 hG))
      (hG.v764192 (i := i + 2) (by norm_num))
  have hP : (8 * s.σ.w095456 + 2) * s.w682452 ≤ G^[i + 12] b :=
    hG.up (hG.v904578 w376869 (h.w396653 hG)) (by omega)
  unfold w119141.w387067
  exact hG.up (hG.v904578 (hG.v904578 hF hT) hP) (by omega)

end w119141.w841495

end w439130.w250134
