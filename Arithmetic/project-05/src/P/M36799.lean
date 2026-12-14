module

public import P.M32113
public import P.M90316

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense]

section w569116
variable (D : v873289 W) {e e' : w131897 → ZMod p} {γ γ' : ℝ → ℝ≥0}

omit [W.IsDense] in
private theorem w651216 (ι : ℕ ↪ ℕ) {d : v954643 p} (hd : d ≠ 0) : w369767 (v489398 p ι d) :=
  (w834876.1 (w063844 ι (fun _ : Unit => d) (linearIndependent_unique_iff.2 hd))).1 ()

private theorem w165834 (ι : ℕ ↪ ℕ) {u : W.M.F} (hu : w610132 u) : (D.B ι).w543273 u := by
  refine (D.B ι).w095315 (fun d hd => ?_) fun φ hφ => ?_
  · have w405995 := w651216 ι hd
    rw [D.link ι 1 d (w485894.const 1) hd, D.one _ w405995, w044525,
      (w386961 w405995.1).w520991 ((w866599 w405995.1).w590214 w405995.1) hu]
  · obtain ⟨i, hi⟩ := eventually_atTop.1 hφ.2
    have dep : DependsOn (w807336 ι i φ) (w490805 p ι i : Set v642603) := fun _ _ e =>
      funext fun d => w968086 ι d.2.1 e
    let B := w036615.v114596 (w490805 p ι i)
    have on : B.w662836 (w851296 W (w807336 ι i φ)) := (w866599 ⟨_, dep⟩).on (w736670.1 dep)
    have neg : B.v480196 W = w457746 W (w490805 p ι i) := one_smul _ _
    have w252960 := (w524001 B.w224517 ⟨B.w252960.1, B.w208856.1.w590214⟩ ⟨B.w252960.2, B.w208856.2.w590214⟩ (w386961 ⟨_, dep⟩)
      (w036615.w626181 on) 1).2
    rw [one_smul] at w252960
    rw [D.w909116 ι φ i hi hφ.1, ← neg, w044525, w252960.w520991 ((w607628 B).1.box _ on _ B.w208856.2).w590214 hu]

omit [W.IsDense] in
private theorem w799470 :
    LinearIndependent (ZMod p) ![(Finsupp.single 0 1 : v954643 p), Finsupp.single 1 1] := by
  refine LinearIndependent.pair_iff.2 fun a b h => ?_
  simpa using And.intro (DFunLike.congr_fun h 0) (DFunLike.congr_fun h 1)

private theorem w126647 (he : w369767 (v908891 e e')) : ∃ (g : w328301) (B : w052702 p W.M), B.m = D.m ∧
    (∀ u, w610132 u → B.w543273 u) ∧ ∀ γ, w485894 p γ → ∀ C s, v812354 p C (fun v => D.w173384 γ (w339665 e e' v)) s =
      g • v812354 p C (fun v => B.F γ (w990774 p (Finsupp.single 0 1) (Finsupp.single 1 1) v)) s := by
  let ι := Function.Embedding.refl ℕ
  have hc : w369767 (v908891 (v724479 p 0) (v724479 p 1)) := w644385.1 (by
    convert w750216 (Fact.out : p.Prime).two_le (Fin.valEmbedding (n := 2)) using 3 with ω α
    fin_cases α <;> rfl)
  obtain ⟨g, hg⟩ := conj' hc.1 he.1 fun c => (hc.2 c).trans (he.2 c).symm
  obtain rfl : w205776 g (v724479 p 0) = e := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  obtain rfl : w205776 g (v724479 p 1) = e' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  refine ⟨g, D.B ι, D.w470404 ι, fun u => w165834 D ι, fun γ hγ C s => ?_⟩
  rw [w862898]
  refine w996528 (fun v _ => ?_) s
  have line : v489398 p ι (w990774 p (Finsupp.single 0 1) (Finsupp.single 1 1) v) = w339665 (v724479 p 0) (v724479 p 1) v := by
    cases v with
    | infty => exact w037283 ι 1
    | coe s => simp only [w990774, w339665, w964112, w246463, w037283, ZMod.natCast_zmod_val]; rfl
  have ne : w990774 p (Finsupp.single 0 1 : v954643 p) (Finsupp.single 1 1) v ≠ 0 := by
    cases v with
    | infty => simp [w990774]
    | coe s => exact fun h => by simpa [w990774] using DFunLike.congr_fun h 0
  rw [D.link ι γ _ hγ ne, line, D.eqv γ hγ g _ (w250976.1 (w418397 hc v).1).1]
  cases v <;> rfl

variable (he : w369767 (v908891 e e')) (hγ : w485894 p γ) (C : Finset (OnePoint (ZMod p))) (s : OnePoint (ZMod p))
include he hγ
theorem w891621 : w225675 (v812354 p C (fun v => D.w173384 γ (w339665 e e' v)) s) ^ 2 =
    ∫ μ, (w047797 C).choose μ (γ μ) ∂D.m := by
  obtain ⟨g, B, hm, -, h⟩ := w126647 D he
  rw [h γ hγ, ← w206583, w446982, w206583, (w047797 C).choose_spec.2.2 _ B _ _ w799470 γ hγ, hm]
theorem w447661 (hγ' : w485894 p γ') (h0 : ∀ μ, γ μ * γ' μ = 0) :
    v812354 p C (fun v => D.w173384 (γ + γ') (w339665 e e' v)) s =
      v812354 p C (fun v => D.w173384 γ (w339665 e e' v)) s ⊞₂ v812354 p C (fun v => D.w173384 γ' (w339665 e e' v)) s := by
  obtain ⟨g, B, -, -, h⟩ := w126647 D he
  rw [h γ hγ, h γ' hγ', h _ (hγ.add hγ'), B.w544407 w799470 hγ hγ' h0, w497732]
theorem w621420 : w521195 (v812354 p C (fun v => D.w173384 γ (w339665 e e' v)) s) := by
  classical
  obtain ⟨g, B, -, w403448, h⟩ := w126647 D he
  rw [h γ hγ]
  refine w521195.g (fun u hu => ?_) g
  rcases C.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · rw [w158315, w468558]
  have := (B.w075728 w799470 hγ C (fun v => if v = a then u else 0) (fun v _ => by
    split_ifs
    exacts [w403448 u hu, B.w338977.cone.zero]) s).2
  rw [w929056 ha fun v _ w573381 => ite_eq_right w573381, ite_eq_left rfl] at this
  exact this.le
omit [W.IsDense] in
theorem w369288 (v : OnePoint (ZMod p)) : v050344 (v908891 e e') (D.w173384 γ (w339665 e e' v)) :=
  ((D.eqv γ hγ).v062926 (w250976.1 (w418397 he v).1).1).mono fun ω ω' h =>
    congrArg Prod.fst ((w418397 he v).2.1 ω ω' h)
omit [W.IsDense] in
theorem w983175 : v050344 (v908891 e e') (v812354 p C (fun v => D.w173384 γ (w339665 e e' v)) s) :=
  (w296129 _).fib C _ s fun v _ => w369288 D he hγ v
theorem w848934 : D.w173384 γ (w339665 e e' s) ⊞₂ D.w173384 γ (w734374 e e' s) = D.w173384 γ e ⊞₂ D.w173384 γ e' := by
  cases s with
  | infty => exact w661912 _ _
  | coe s =>
    simpa only [w339665, w734374, nsmul_eq_mul] using
      Le.v246168 (D.eqv γ hγ) (D.eqv γ hγ) (D.le hγ hγ fun _ _ => le_rfl) s.val he
end w569116

section Frames
variable {n : ℕ}
omit [W.IsDense] in
theorem w228368.w788873 {D : v873289 W} {E₁ E₂ : w131897 → ZMod (p ^ n)} {𝒦 : Set W.M.F} (h : w228368 D ![E₁, E₂] 𝒦)
    {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, w485894 p (γ i)) : w080701.w901719 D n γ E₁ ∈ 𝒦 ∧ w080701.w901719 D n γ E₂ ∈ 𝒦 :=
  ⟨h.w901719 hγ 0, h.w901719 hγ 1⟩
def w536684 (R : Type) [CommRing R] : OnePoint (ZMod p) → Matrix (Fin 2) (Fin 2) R
  | OnePoint.infty => !![0, 1; 1, 0]
  | (s : ZMod p) => !![1, s.val; 0, 1]
def w644145 (E₁ E₂ : w131897 → ZMod (p ^ n)) (s : OnePoint (ZMod p)) : w131897 → ZMod (p ^ n) :=
  w111980 (w536684 _ s 0) ![E₁, E₂]

omit [Fact p.Prime] in
theorem w837892 (R : Type) [CommRing R] (s : OnePoint (ZMod p)) : IsUnit (w536684 R s) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  cases s <;> simp [w536684]
omit [Fact p.Prime] in
theorem w729585 {R : Type} [CommRing R] (E₁ E₂ : w131897 → R) (s : OnePoint (ZMod p)) :
    v957874 (w536684 R s 0) ![E₁, E₂] = w339665 E₁ E₂ s ∧ v957874 (w536684 R s 1) ![E₁, E₂] = w734374 E₁ E₂ s := by
  cases s <;> constructor <;> funext ω <;> simp [v957874, w536684, w339665, w734374]

variable (E₁ E₂ : w131897 → ZMod (p ^ (n + 1))) (s : OnePoint (ZMod p))
private theorem w329942 (i : ℕ) (α : Fin 2) :
    w020511 i (w536684 _ s α) ![E₁, E₂] = v957874 (w536684 _ s α) ![w117678 p i ∘ E₁, w117678 p i ∘ E₂] := by
  funext ω
  cases s <;> fin_cases α <;> simp [-ZMod.castHom_apply, w020511, v957874, w536684, w790421]
theorem w058945 {i : ℕ} (hi : i < n + 1) :
    w117678 p i ∘ w644145 E₁ E₂ s = w339665 (w117678 p i ∘ E₁) (w117678 p i ∘ E₂) s := by
  rw [w644145, w302150 _ _ hi, w329942, (w729585 _ _ s).1]
omit [Fact p.Prime] in
theorem w343518 (i : ℕ) : w117678 p i ∘ w734374 E₁ E₂ s = w734374 (w117678 p i ∘ E₁) (w117678 p i ∘ E₂) s := by
  cases s <;> rfl
private theorem w886217 :
    (fun α => w111980 (w536684 _ s α) ![E₁, E₂]) = ![w644145 E₁ E₂ s, w734374 E₁ E₂ s] := by
  refine funext (Fin.forall_fin_two.2 ⟨rfl, funext fun ω => (w510632 _).1 (funext fun i => ?_)⟩)
  have := w302150 (w536684 _ s 1) ![E₁, E₂] i.2
  rw [w329942, (w729585 _ _ s).2, ← w343518] at this
  exact congrFun this ω
theorem w549847 : w933111 ![E₁, E₂] ![w644145 E₁ E₂ s, w734374 E₁ E₂ s] :=
  w886217 E₁ E₂ s ▸ w259813 _ (w837892 _ s)

variable {E₁ E₂} {D : v873289 W} (hE : w369767 (v908891 E₁ E₂))
include hE
theorem w401204 : w369767 (v908891 (w644145 E₁ E₂ s) (w734374 E₁ E₂ s)) :=
  w644385.1 ((w549847 E₁ E₂ s).w405995 (w644385.2 hE))
theorem w024589 {i : ℕ} (hi : i < n + 1) : w369767 (v908891 (w117678 p i ∘ E₁) (w117678 p i ∘ E₂)) := by
  obtain ⟨h₁, h₂, ind⟩ := w250976.1 hE
  exact w250976.2 ⟨h₁.comp (w898873 hi), h₂.comp (w898873 hi),
    ind.mono (fun _ _ => congrArg _) fun _ _ => congrArg _⟩
theorem w816636 (hp : 3 ≤ p) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, w485894 p (γ i)) (hγ' : ∀ i, w485894 p (γ' i))
    {x y : W.M.F} (hx : v050344 (w339665 E₁ E₂ s) x) (hy : v050344 (w734374 E₁ E₂ s) y)
    (w733626 : w623087 (w532075 W _ (w339665 E₁ E₂ s)) x (w901719 D _ γ (w339665 E₁ E₂ s)))
    (ny : w623087 (w532075 W _ (w734374 E₁ E₂ s)) y (w901719 D _ γ' (w734374 E₁ E₂ s))) :
    w623087 (w075987 W _ ![E₁, E₂]) (x ⊞₂ y) (w901719 D _ γ (w644145 E₁ E₂ s) ⊞₂ w901719 D _ γ' (w734374 E₁ E₂ s)) := by
  obtain ⟨l₀, l₁⟩ := w729585 E₁ E₂ s
  have := w796551 (D := D) (w644385.2 hE) (w837892 _ s) (γ := ![γ, γ']) (x := ![x, y])
    (Fin.forall_fin_two.2 ⟨hγ, hγ'⟩) (Fin.forall_fin_two.2 ⟨l₀ ▸ hx, l₁ ▸ hy⟩)
    (Fin.forall_fin_two.2 ⟨l₀ ▸ w733626, l₁ ▸ ny⟩) hp
  rwa [w441121, w441121, congrFun (w886217 E₁ E₂ s) 1] at this
theorem w373925 {δ : ℕ → ℝ → ℝ≥0} (hδ : ∀ i, w485894 p (δ i)) :
    w901719 D _ δ (w644145 E₁ E₂ s) ⊞₂ w901719 D _ δ (w734374 E₁ E₂ s) = w901719 D _ δ E₁ ⊞₂ w901719 D _ δ E₂ := by
  have split : ∀ {L₁ L₂ : w131897 → ZMod (p ^ (n + 1))}, w369767 (v908891 L₁ L₂) → w901719 D _ δ L₁ ⊞₂ w901719 D _ δ L₂ =
      w381257 (Finset.range (n + 1)) fun i => D.w173384 (δ i) (w117678 p i ∘ L₁) ⊞₂ D.w173384 (δ i) (w117678 p i ∘ L₂) := fun hL => by
    obtain ⟨𝒦, h⟩ := w904035 D (w644385.2 hL)
    exact (h.flat.w761187 (fun i hi => h.w173384 (hδ i) 0 i (Finset.mem_range.1 hi))
      fun i hi => h.w173384 (hδ i) 1 i (Finset.mem_range.1 hi)).symm
  rw [split hE, split (w401204 s hE)]
  refine w660159 fun i hi => ?_
  rw [w058945 _ _ _ (Finset.mem_range.1 hi), w343518,
    w848934 D (w024589 hE (Finset.mem_range.1 hi)) (hδ i)]
end Frames

end w357961.w080701
