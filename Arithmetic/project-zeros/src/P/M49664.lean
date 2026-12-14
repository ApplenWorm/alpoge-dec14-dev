module

public import P.M38940
import P.M52599
import P.M94857
import P.M82133
import P.M74183
import P.M28661

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v493898.w919667

open w357961 w357961.w080701 w357961.w560388 w903466 w920300.v493898

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W}

def w881442 {n r : ℕ} {ν Θ : Type} (u : Fin (r + 1) × ν → (ZMod (p ^ n))ˣ)
    (φ : Fin (r + 1) × ν → Θ → (Fin (r + 1) × ν → ZMod (p ^ n)) → ZMod (p ^ n)) (k : ℕ) (t : Θ)
    (e : Fin (r + 1) × ν → ZMod (p ^ n)) : Fin (r + 1) × ν → ZMod (p ^ n) :=
  fun x => if (x.1 : ℕ) < k then (u x : ZMod (p ^ n)) * e x + φ x t e else e x

theorem w408965 {n r : ℕ} {ν Θ : Type} (u : Fin (r + 1) × ν → (ZMod (p ^ n))ˣ)
    (φ : Fin (r + 1) × ν → Θ → (Fin (r + 1) × ν → ZMod (p ^ n)) → ZMod (p ^ n))
    (hφ : ∀ x t (X X' : Fin (r + 1) × ν → ZMod (p ^ n)), (∀ x', x'.1 < x.1 → X x' = X' x') → φ x t X = φ x t X')
    (k : ℕ) (t : Θ) : Function.Injective (w881442 (p := p) u φ k t) := by
  intro e e' h
  suffices H : ∀ m : ℕ, ∀ x : Fin (r + 1) × ν, (x.1 : ℕ) < m → e x = e' x by
    funext x
    exact H _ x (Nat.lt_succ_self _)
  intro m
  induction m with
  | zero => intro x hx; exact absurd hx (Nat.not_lt_zero _)
  | succ m ih =>
    intro x hx
    have w800715 : ∀ x', x'.1 < x.1 → e x' = e' x' := fun x' hx' =>
      ih x' (lt_of_lt_of_le (Fin.lt_def.1 hx') (Nat.lt_succ_iff.1 hx))
    have hx' := congrFun h x
    simp only [w881442] at hx'
    split_ifs at hx' with hk
    · rw [hφ x t e e' w800715] at hx'
      exact (Units.mul_right_inj (u x)).1 (add_right_cancel hx')
    · exact hx'

theorem w723504 (S : w911996 D) {n r : ℕ} {ν : Type} [Fintype ν] [DecidableEq ν]
    {A : Fin (r + 1) × ν → ℕ → ℝ → ℝ≥0} (hA : ∀ x, w883580.w849085 n (A x))
    {G : w131897 → Fin (r + 1) × ν → ZMod (p ^ n)} (hG : w369767 G) (l : Fin (r + 1)) :
    w883580.Cone.v896483 S n A G =
      w883580.Cone.v896483 S n (fun x : {x : Fin (r + 1) × ν // x.1 < l} => A x) (fun ω x => G ω x) ⊞₂
        w883580.Cone.v896483 S n (fun x : {x : Fin (r + 1) × ν // l ≤ x.1} => A x) (fun ω x => G ω x) := by
  obtain ⟨ℒ, w900957, hmem, -, -⟩ := S.w500293 (E := fun x ω => G ω x) hG
  have hu : ∀ x, w883580.w255659 S n (A x) (fun ω => G ω x) ∈ ℒ :=
    fun x => hmem x _ (w883580.Cone.w616143 S (hA x))
  have huniv : (Finset.univ : Finset (Fin (r + 1) × ν)) =
      Finset.univ.map (Function.Embedding.subtype fun x : Fin (r + 1) × ν => x.1 < l) ∪
        Finset.univ.map (Function.Embedding.subtype fun x : Fin (r + 1) × ν => l ≤ x.1) := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_map, true_and, true_iff,
      Function.Embedding.coe_subtype]
    rcases lt_or_ge x.1 l with h | h
    · exact Or.inl ⟨⟨x, h⟩, rfl⟩
    · exact Or.inr ⟨⟨x, h⟩, rfl⟩
  have hd : Disjoint (Finset.univ.map (Function.Embedding.subtype fun x : Fin (r + 1) × ν => x.1 < l))
      (Finset.univ.map (Function.Embedding.subtype fun x : Fin (r + 1) × ν => l ≤ x.1)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coe_subtype] at h1 h2
    obtain ⟨a, rfl⟩ := h1
    obtain ⟨b, hb⟩ := h2
    exact absurd a.2 (not_lt.2 (hb ▸ b.2))
  simp only [w883580.Cone.v896483]
  rw [huniv, w900957.w300962 hd (fun i _ => hu i), w900957.w200271 _ (fun i _ => hu _),
    w900957.w200271 _ (fun i _ => hu _)]
  rfl

theorem w313369 (S : w911996 D) {n r : ℕ} {ν Θ : Type} [Fintype ν] [DecidableEq ν] [Fintype Θ]
    {A : Fin (r + 1) × ν → ℕ → ℝ → ℝ≥0} (hA : ∀ x, w883580.w849085 n (A x)) {ϱ : ℝ≥0}
    (w041845 : ∀ x, ∀ μ ∈ v383305 p, A x 0 μ ≤ ϱ) (B : Fin (r + 1) → w036615) {Γ Γ' : Fin (r + 1) → Type}
    [∀ l, Fintype (Γ l)] [∀ l, Fintype (Γ' l)] (G : ∀ l, w131897 → Γ l) (hG : ∀ l, (B l).Is (G l))
    (G' : ∀ l, w131897 → Γ' l) (η₁ η₂ : Fin (r + 1) → ℝ) (h₁ : ∀ l, dist (w851296 W (G l)) (w851296 W (G' l)) ≤ η₁ l)
    {T : w131897 → Θ} {E : w131897 → Fin (r + 1) × ν → ZMod (p ^ n)} (hT : ∀ l, w704569 T (G' l))
    (w800715 : ∀ l, w704569 (fun ω (x : {x : Fin (r + 1) × ν // x.1 < l}) => E ω x) (G' l))
    (hU : ∀ l, w369767 (v908891 (fun ω (x : {x : Fin (r + 1) × ν // l ≤ x.1}) => E ω x) (G' l)))
    (u : Fin (r + 1) × ν → (ZMod (p ^ n))ˣ)
    (φ : Fin (r + 1) × ν → Θ → (Fin (r + 1) × ν → ZMod (p ^ n)) → ZMod (p ^ n))
    (hφ : ∀ x t (X X' : Fin (r + 1) × ν → ZMod (p ^ n)), (∀ x', x'.1 < x.1 → X x' = X' x') → φ x t X = φ x t X')
    (w310462 : ∀ l, ∃ y₀ : W.M.F, (B l).w662836 y₀ ∧
      dist (w883580.Cone.v896483 S n (fun x : {x : Fin (r + 1) × ν // x.1 < l} => A x)
        fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω)) y₀ ≤ η₂ l)
    (w374189 : ∀ l, ∃ z₀ : W.M.F, (B l).w932892 W z₀ ∧
      dist (w883580.Cone.v896483 S n (fun x : {x : Fin (r + 1) × ν // l ≤ x.1} => A x) fun ω x => E ω x) z₀ ≤ η₂ l)
    (l : Fin (r + 1)) :
    dist (v815277 W (B l) ϱ (w883580.Cone.v896483 S n A fun ω x =>
        if (x.1 : ℕ) < (l : ℕ) + 1 then (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω) else E ω x))
      (w883580.Cone.v896483 S n A fun ω x =>
        if (x.1 : ℕ) < (l : ℕ) then (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω) else E ω x) ≤
      2 * ϱ * η₁ l + 4 * η₂ l := by
  classical
  obtain ⟨w076856, -, hI0⟩ := w250976.1 (hU 0)
  let e0 : ({x : Fin (r + 1) × ν // (0 : Fin (r + 1)) ≤ x.1} → ZMod (p ^ n)) ≃
      (Fin (r + 1) × ν → ZMod (p ^ n)) :=
    { toFun := fun g x => g ⟨x, Fin.zero_le _⟩, invFun := fun f x => f x,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have hE : w369767 E := w076856.comp (w546029 e0)
  have hI : Indep E (G' 0) :=
    hI0.mono (fun ω ω' h => funext fun x => congrFun h ⟨x, Fin.zero_le _⟩) (fun _ _ h => h)
  have hV : ∀ k : ℕ, w369767 fun ω => w881442 u φ k (T ω) (E ω) := by
    intro k
    let w160708 : Γ' 0 → (Fin (r + 1) × ν → ZMod (p ^ n)) ≃ (Fin (r + 1) × ν → ZMod (p ^ n)) := fun γ =>
      if h : ∃ ω, G' 0 ω = γ then
        Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (w408965 u φ hφ k (T h.choose)))
      else Equiv.refl _
    have key := (Indep.w381272 hE hI w160708).1
    convert key using 1
    funext ω
    have h : ∃ ω', G' 0 ω' = G' 0 ω := ⟨ω, rfl⟩
    dsimp only [w160708]
    rw [dif_pos h, Equiv.ofBijective_apply, hT 0 _ _ h.choose_spec]
  have w844436 : w369767 fun ω (x : {x : Fin (r + 1) × ν // x.1 < l}) =>
      (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω) := by
    let res : (Fin (r + 1) × ν → ZMod (p ^ n)) →+ ({x : Fin (r + 1) × ν // x.1 < l} → ZMod (p ^ n)) :=
      { toFun := fun g x => g x, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hs : Function.Surjective res := fun g =>
      ⟨fun x => if h : x.1 < l then g ⟨x, h⟩ else 0, funext fun x => by simp [res, x.2]⟩
    have := (hV l).comp (w904530 res hs)
    convert this using 1
    funext ω x
    simp [res, w881442, Fin.lt_def.1 x.2]
  have hfix : v050344 (G' l) (w883580.Cone.v896483 S n (fun x : {x : Fin (r + 1) × ν // x.1 < l} => A x)
      fun ω x => (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω)) := by
    refine v050344.mono (w883580.Cone.w320221 S (fun x => hA x) w844436) ?_
    intro ω ω' h
    have hT' := hT l ω ω' h
    have hL := w800715 l ω ω' h
    funext x
    have hx : E ω x = E ω' x := congrFun hL x
    show (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω) = (u x : ZMod (p ^ n)) * E ω' x + φ x (T ω') (E ω')
    rw [hx, hT', hφ (x : Fin (r + 1) × ν) (T ω') (E ω) (E ω')
      (fun x' hx' => congrFun hL ⟨x', lt_trans hx' x.2⟩)]
  let f : Fin (r + 1) × ν → Γ' l → ZMod (p ^ n) := fun x γ =>
    if h : ∃ ω, G' l ω = γ then φ x (T h.choose) (E h.choose) else 0
  have hf : ∀ ω (x : Fin (r + 1) × ν), x.1 = l → f x (G' l ω) = φ x (T ω) (E ω) := by
    intro ω x hxl
    have h : ∃ ω', G' l ω' = G' l ω := ⟨ω, rfl⟩
    dsimp only [f]
    rw [dif_pos h, hT l _ _ h.choose_spec]
    have hL := w800715 l _ _ h.choose_spec
    exact hφ x (T ω) _ _ (fun x' hx' => congrFun hL ⟨x', hxl ▸ hx'⟩)
  let u' : {x : Fin (r + 1) × ν // l ≤ x.1} → (ZMod (p ^ n))ˣ := fun x => if x.1.1 = l then u x else 1
  let φ' : {x : Fin (r + 1) × ν // l ≤ x.1} → Γ' l → ZMod (p ^ n) := fun x γ =>
    if x.1.1 = l then f x γ else 0
  have w417284 : w369767 (fun ω (x : Fin (r + 1) × ν) =>
      if (x.1 : ℕ) < (l : ℕ) + 1 then (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω) else E ω x) := hV _
  have w736210 : w369767 (fun ω (x : Fin (r + 1) × ν) =>
      if (x.1 : ℕ) < (l : ℕ) then (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω) else E ω x) := hV _
  rw [w723504 S hA w417284 l, w723504 S hA w736210 l]
  have w206306 : (fun ω (x : {x : Fin (r + 1) × ν // x.1 < l}) =>
      if ((x : Fin (r + 1) × ν).1 : ℕ) < (l : ℕ) + 1 then (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω)
        else E ω x) = fun ω (x : {x : Fin (r + 1) × ν // x.1 < l}) => (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω) := by
    funext ω x
    have hx : ((x : Fin (r + 1) × ν).1 : ℕ) < (l : ℕ) + 1 := by
      have := Fin.lt_def.1 x.2
      omega
    rw [if_pos hx]
  have w971163 : (fun ω (x : {x : Fin (r + 1) × ν // x.1 < l}) =>
      if ((x : Fin (r + 1) × ν).1 : ℕ) < (l : ℕ) then (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω)
        else E ω x) = fun ω (x : {x : Fin (r + 1) × ν // x.1 < l}) => (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω) := by
    funext ω x
    rw [if_pos (Fin.lt_def.1 x.2)]
  have w761728 : (fun ω (x : {x : Fin (r + 1) × ν // l ≤ x.1}) =>
      if ((x : Fin (r + 1) × ν).1 : ℕ) < (l : ℕ) + 1 then (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω)
        else E ω x) = fun ω (x : {x : Fin (r + 1) × ν // l ≤ x.1}) => (u' x : ZMod (p ^ n)) * E ω x + φ' x (G' l ω) := by
    funext ω x
    by_cases hxl : (x : Fin (r + 1) × ν).1 = l
    · have hx : ((x : Fin (r + 1) × ν).1 : ℕ) < (l : ℕ) + 1 := by rw [hxl]; omega
      rw [if_pos hx]
      dsimp only [u', φ']
      rw [if_pos hxl, if_pos hxl, hf ω x hxl]
    · have h2 : ((x : Fin (r + 1) × ν).1 : ℕ) ≠ l := fun h => hxl (Fin.ext h)
      have h3 := Fin.le_def.1 x.2
      have hx : ¬ ((x : Fin (r + 1) × ν).1 : ℕ) < (l : ℕ) + 1 := by omega
      rw [if_neg hx]
      dsimp only [u', φ']
      rw [if_neg hxl, if_neg hxl, Units.val_one, one_mul, add_zero]
  have w795263 : (fun ω (x : {x : Fin (r + 1) × ν // l ≤ x.1}) =>
      if ((x : Fin (r + 1) × ν).1 : ℕ) < (l : ℕ) then (u x : ZMod (p ^ n)) * E ω x + φ x (T ω) (E ω)
        else E ω x) = fun ω (x : {x : Fin (r + 1) × ν // l ≤ x.1}) => E ω x := by
    funext ω x
    rw [if_neg (not_lt.2 (Fin.le_def.1 x.2))]
  rw [w206306, w971163, w761728, w795263]
  have key := w873488 S (σ := {x : Fin (r + 1) × ν // l ≤ x.1}) (A := fun x => A x)
    (fun x => hA x) (fun x => w041845 x) (hG l) (h₁ l) (F := fun ω x => E ω x) (hU l) (η₃ := 0)
    ⟨_, hfix, by rw [dist_self]⟩ (w310462 l) (w374189 l) u' φ'
  refine le_of_le_of_eq key ?_
  ring

end w920300.v493898.w919667

end
