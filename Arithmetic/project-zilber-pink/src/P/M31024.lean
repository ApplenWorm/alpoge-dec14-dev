module

public import P.M28180

namespace w357961.w534253.w357961.w080701.w352282
export _root_.w357961.w080701.w352282 (w632751 w012118 w362617 w266286 w654201 w576648)
export _root_.w357961.w080701.w352282 (w044284)
end w357961.w534253.w357961.w080701.w352282
namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w199037 w710531 w794165 w436754 w040912 w664046)
export _root_.w357961.w080701 (w778117)
end w357961.w534253.w357961.w080701
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace w357961.w534253.w357961.w080701.w352282
open _root_.w357961 _root_.w357961.w080701 _root_.w357961.w080701.w352282

open w903466 v767560

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ}

abbrev w835325 (p j a b : ℕ) : w131897 → ZMod (p ^ (j + 1)) × ZMod (p ^ (j + 1)) := v908891 (w694725 p j a) (w694725 p j b)

def w653931 (p j a b : ℕ) [Fact p.Prime] : w131897 → (Fin (j + 1) → ZMod p) × (Fin (j + 1) → ZMod p) :=
  Prod.map (w697364 p (j + 1)) (w697364 p (j + 1)) ∘ w835325 p j a b

def w112213 (W : w630197 p) (j m m' : ℕ) : W.M.F :=
  w654201 W (w112442 p j 0 1 ∪ w112442 p j m m') (w835325 p j 0 1) (w835325 p j m m')

def w489722 (W : w630197 p) (j m m' : ℕ) : W.M.F :=
  w654201 W (w112442 p j 0 1 ∪ w112442 p j m m') (w653931 p j 0 1) (w653931 p j m m')

def w964575 (j : ℕ) (θ : ℝ≥0) (u : W.M.F) (i : ℕ) : W.M.F := u ⊞₂ θ • w112213 W j (2 * i + 2) (2 * i + 3)

def w106172 (W : w630197 p) (j : ℕ) : W.M.F := w532075 W (j + 1) (w694725 p j 0) ⊞₂ w532075 W (j + 1) (w694725 p j 1)

theorem w183347 {a b : ℕ} (h : a ≠ b) : v893965 (w112442 p j a b) (w653931 p j a b) := by
  unfold w653931
  exact (w928487 h).v754893 ((w697364 p (j + 1)).bijective.prodMap (w697364 p (j + 1)).bijective)

theorem w165895 (D : v873289 W) (γ γ' : ℕ → ℝ → ℝ≥0) (a b : ℕ) :
    w668941 (w750049 D γ) (w750049 D γ') (w653931 p j a b) =
      w901719 D (j + 1) γ (w694725 p j a) ⊞₂ w901719 D (j + 1) γ' (w694725 p j b) := by
  simp only [w668941, w750049, w653931]
  congr 2 <;> funext ω <;> simp [Function.comp]

omit [Fact p.Prime] in
theorem w506833 {a b d : ℕ} (ha : a < d) (hb : b < d) :
    w112442 p j a b ⊆ w490805 (p ^ (j + 1)) w509575 d := by
  intro x hx
  simp only [w112442, w490805, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_range] at hx ⊢
  rcases hx with rfl | rfl
  exacts [⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩]

theorem w082672 {Γ : Type} [Fintype Γ] [AddCommGroup Γ] {e e' : w131897 → Γ} (h : w369767 (v908891 e e')) :
    w369767 (v908891 (fun ω => e ω + e' ω) e') := by
  have hf : Function.Bijective fun q : Γ × Γ => (q.1 + q.2, q.2) :=
    Function.bijective_iff_has_inverse.2 ⟨fun q => (q.1 - q.2, q.2), fun q => by simp,
        fun q => by simp⟩
  exact w879404 h hf

private theorem w031366 {A B C : Type} {a : w131897 → A} {b : w131897 → B} (f : A → B → C) :
    w704569 (fun ω => f (a ω) (b ω)) (v908891 a b) :=
  fun _ _ h => congrArg (fun q : A × B => f q.1 q.2) h

private theorem w689621 {Z : w131897 → ZMod (p ^ (j + 1))} (w512847 : Loc Z) {a b : ℕ} (hab : a ≠ b)
    (h : w704569 Z (v908891 (w694725 p j a) (w694725 p j b))) : w964890 (w112442 p j a b) (w851296 W Z) :=
  ((w866599 w512847).mono h).w658189 (w928487 hab).v616128

private theorem w418105 (c c' : ZMod p) (a b : ℕ) :
    w704569 (v132842 c c' (w694725 p j a) (w694725 p j b)) (v908891 (w694725 p j a) (w694725 p j b)) :=
  w031366 fun x y => (w697364 p (j + 1)).symm (c • w697364 p (j + 1) x + c' • w697364 p (j + 1) y)

private theorem w960791 (a b : ℕ) : w704569 (w653931 p j a b) (w835325 p j a b) := by
  unfold w653931; exact w733382 _ _

private theorem w878979 (a b : ℕ) : w704569 (w835325 p j a b) (w653931 p j a b) := fun ω ω' h => by
  simpa [w653931] using congrArg (Prod.map (w697364 p (j + 1)).symm (w697364 p (j + 1)).symm) h

variable [W.IsDense] {d : ℕ} {Ξ w264715 : W.M.F}

private theorem w632224 (D : v873289 W) : w851296 W (w653931 p j 0 1) =
    w901719 D (j + 1) (fun _ => 1) (w694725 p j 0) ⊞₂ w901719 D (j + 1) (fun _ => 1) (w694725 p j 1) := by
  rw [w918709 (w288083 0).w405995, w918709 (w288083 1).w405995,
    ← ((w288083 0).v255836 (w288083 1)
      (Finset.disjoint_singleton.2 (w325307.not.2 zero_ne_one)) |> w878789).1]
  exact w715882 (w960791 0 1) (w878979 0 1)

theorem v977017.w558460 (R : v977017 W j d Ξ w264715) {a b : ℕ} (ha : a < d) (hb : b < d) (hab : a ≠ b) :
    w560912.w746031 Ξ w264715 (w851296 W (v132842 1 1 (w694725 p j a) (w694725 p j b))) := by
  obtain ⟨D⟩ := w480219 (W := W)
  have hU : w369767 (v132842 (1 : ZMod p) 1 (w694725 p j a) (w694725 p j b)) :=
    (w477848 (w500738 one_ne_zero 1 (w928487 hab).w405995)).1
  have h := R.w117678 D (fun _ => 1) (fun _ => w485894.const 1) _ hU fun i hi => by
    rw [w531014 1 1 _ _ hi]
    intro ω ω' h
    have ha' := congrFun h ⟨a, ha⟩
    have hb' := congrFun h ⟨b, hb⟩
    simp only at ha' hb'
    simp [ha', hb']
  rwa [w918709 hU] at h

omit [W.IsDense] in
theorem v977017.w367966 (R : v977017 W j d Ξ w264715) (D : v873289 W) {γ : ℕ → ℝ → ℝ≥0}
    (hγ : ∀ i, w485894 p (γ i)) {a : ℕ}
    (ha : a < d) : w560912.w746031 Ξ w264715 (w901719 D (j + 1) γ (w694725 p j a)) := by
  refine R.w117678 D γ hγ _ (w288083 a).w405995 fun i _ ω ω' h => ?_
  have := congrFun h ⟨a, ha⟩
  simpa using this

theorem v977017.w285349 (R : v977017 W j d Ξ w264715) (hp : 3 ≤ p) {a b : ℕ} (ha : a < d) (hb : b < d)
    (hab : a ≠ b) :
    w623087 Ξ (w851296 W fun ω => w694725 p j a ω + w694725 p j b ω) (w851296 W (v132842 1 1 (w694725 p j a) (w694725 p j b))) := by
  have hU := (w928487 (p := p) (j := j) hab).w405995
  have hP : w369767 (v132842 (1 : ZMod p) 1 (w694725 p j a) (w694725 p j b)) :=
      (w477848 (w500738 one_ne_zero 1 hU)).1
  have hS : w369767 fun ω => w694725 p j a ω + w694725 p j b ω := (w477848 (w082672 hU)).1
  unfold w623087
  rw [R.two a ha b hb hab _ _ (w689621 hS.1 hab (w031366 (· + ·)))
    (w689621 hP.1 hab (w418105 1 1 a b))]
  exact w513883 hp hU

theorem v977017.w380995 (R : v977017 W j d Ξ w264715) (hp : 3 ≤ p) {m m' : ℕ} (hm : 2 ≤ m ∧ 2 ≤ m' ∧ m ≠ m')
    (hd : m < d ∧ m' < d)
    {u b : W.M.F} (hu : v050344 (w835325 p j 0 1) u) (hb : v050344 (w835325 p j 0 1) b) (w091031 : w560912.w746031 Ξ w264715 b)
    (w305471 : w623087 (w106172 W j) u b) (θ : ℝ≥0) :
    w623087 Ξ (u ⊞₂ θ • w112213 W j m m') (b ⊞₂ θ • w489722 W j m m') ∧
      w560912.w746031 Ξ w264715 (b ⊞₂ θ • w489722 W j m m') := by
  obtain ⟨w271595, w931383, hmm⟩ := hm
  obtain ⟨w424745, w185296⟩ := hd
  have d0 : 0 < d := by omega
  have d1 : 1 < d := by omega
  have hIJ : Disjoint (w112442 p j 0 1) (w112442 p j m m') := w288986 (by omega)
  have w122443 : w560912.w746031 Ξ w264715 (w457746 W (w112442 p j 0 1 ∪ w112442 p j m m')) :=
    R.neg _ (Finset.union_subset (w506833 d0 d1) (w506833 w424745 w185296))
  have w548221 := w543049 R.w224517
  have i0 := (w928487 (p := p) (j := j) (show 0 ≠ m by omega)).v255836
      (w928487 (show 1 ≠ m' by omega))
    (w288986 (by omega))
  have w609057 : Indep (fun ω => w694725 p j 0 ω + w694725 p j m ω) (fun ω => w694725 p j 1 ω + w694725 p j m' ω) :=
    i0.mono (w031366 (· + ·)) (w031366 (· + ·))
  have w370917 : Indep (v132842 (1 : ZMod p) 1 (w694725 p j 0) (w694725 p j m))
      (v132842 (1 : ZMod p) 1 (w694725 p j 1) (w694725 p j m')) :=
    i0.mono (w418105 1 1 0 m) (w418105 1 1 1 m')
  have w459056 : w851296 W (fun ω => w835325 p j 0 1 ω + w835325 p j m m' ω) =
      w851296 W (fun ω => w694725 p j 0 ω + w694725 p j m ω) ⊞₂ w851296 W (fun ω => w694725 p j 1 ω + w694725 p j m' ω) :=
    (w878789 w609057).1
  have w121947 : w851296 W (fun ω => w653931 p j 0 1 ω + w653931 p j m m' ω) =
      w851296 W (v132842 (1 : ZMod p) 1 (w694725 p j 0) (w694725 p j m)) ⊞₂
        w851296 W (v132842 (1 : ZMod p) 1 (w694725 p j 1) (w694725 p j m')) := by
    rw [← (w878789 w370917).1]
    refine w715882 (fun ω ω' h => ?_) (fun ω ω' h => ?_) <;>
      [have e := congrArg (Prod.map (w697364 p (j + 1)) (w697364 p (j + 1))) h;
        have e := congrArg (Prod.map (w697364 p (j + 1)).symm (w697364 p (j + 1)).symm) h] <;>
      exact Prod.ext (by simpa [v132842, w653931] using congrArg Prod.fst e)
        (by simpa [v132842, w653931] using congrArg Prod.snd e)
  have w507001 : w560912.w746031 Ξ w264715 (w851296 W (fun ω => w653931 p j 0 1 ω + w653931 p j m m' ω)) :=
    w121947 ▸ w548221.box _ (R.w558460 d0 w424745 (by omega)) _ (R.w558460 d1 w185296 (by omega))
  have w824006 : w623087 Ξ (w851296 W (fun ω => w835325 p j 0 1 ω + w835325 p j m m' ω))
      (w851296 W (fun ω => w653931 p j 0 1 ω + w653931 p j m m' ω)) := by
    rw [w459056, w121947]
    refine (w885876 R.w224517 (R.w558460 d0 w424745 (by omega)) (R.w558460 d1 w185296 (by omega))
      (R.w285349 hp d0 w424745 (by omega)) (R.w285349 hp d1 w185296 (by omega))).2 (le_of_eq ?_)
    rw [(w878789 w609057).2, (w878789 w370917).2]
  have hI := w928487 (p := p) (j := j) zero_ne_one
  have w763547 := hI.v908891 (w928487 hmm) hIJ
  have w237306 : ∀ {Γ : Type} {Z : w131897 → Γ}, Loc Z →
      w704569 Z (v908891 (w835325 p j 0 1) (w835325 p j m m')) →
      w530770 (w851296 W Z) (w457746 W (w112442 p j 0 1 ∪ w112442 p j m m')) = -w225675 (w851296 W Z) ^ 2 := by
    intro Γ Z w512847 hf
    have hon : (w036615.v114596 (w112442 p j 0 1 ∪ w112442 p j m m')).w662836 (w851296 W Z) :=
      w576648 w763547.is ((w866599 w512847).mono hf)
    have := w044284 hon
    rw [w763547.is.top (W := W), w953222] at this
    rw [w761826 (W := W) w512847, ← w040912 (W := W) w763547.w405995.1 hf]
    unfold w903466.w478944 at this
    linarith [w903466.w044525 (w851296 W Z) (w457746 W (w112442 p j 0 1 ∪ w112442 p j m m')),
      w903466.w044525 (w851296 W Z) (w851296 W (v908891 (w835325 p j 0 1) (w835325 p j m m')))]
  have w697152 : Loc fun ω => w835325 p j 0 1 ω + w835325 p j m m' ω := w763547.w405995.1.w966344 (w031366 (· + ·))
  have w900527 : w704569 (fun ω => w653931 p j 0 1 ω + w653931 p j m m' ω) (v908891 (w835325 p j 0 1) (w835325 p j m m')) :=
    w031366 fun x y =>
      Prod.map (w697364 p (j + 1)) (w697364 p (j + 1)) x + Prod.map (w697364 p (j + 1)) (w697364 p (j + 1)) y
  have w905124 : w623087 Ξ (w112213 W j m m') (w489722 W j m m') := by
    refine (w885876 R.w224517 w507001 w122443 w824006 (w269777 _ _)).2 (le_of_eq ?_)
    rw [w237306 (w763547.w405995.1.w966344 w900527) w900527, w237306 w697152 (w031366 (· + ·)), w824006.v008408.2.1]
  have w628128 : w560912.w746031 Ξ w264715 (w489722 W j m m') := w548221.box _ w507001 _ w122443
  have w527512 : w623087 Ξ u b := by
    unfold w623087; rwa [R.two 0 d0 1 d1 zero_ne_one u b (hu.w658189 hI.v616128) (hb.w658189 hI.v616128)]
  have w106672 : w851296 W (w653931 p j 0 1) = w851296 W (w835325 p j 0 1) := w715882 (w960791 0 1) (w878979 0 1)
  have w533930 : w560912.w746031 Ξ w264715 (w851296 W (w835325 p j 0 1)) := by
    obtain ⟨D⟩ := w480219 (W := W)
    rw [← w106672, w632224 D]
    exact w548221.box _ (R.w367966 D (fun _ => w485894.const 1) d0) _
        (R.w367966 D (fun _ => w485894.const 1) d1)
  have w804380 := w664046 R.w224517 w091031 w533930 (x := u)
  rw [show w831518 Ξ u b = 0 from w527512, zero_mul, add_zero] at w804380
  obtain ⟨B, hB, w109975⟩ := (w012118 (W := W) hI (w928487 hmm) hIJ).1
  obtain ⟨B', hB', w597141⟩ := (w012118 (W := W) (w183347 zero_ne_one) (w183347 hmm) hIJ).1
  have w619306 : v050344 (w653931 p j 0 1) b := hb.mono (w878979 0 1)
  have pu := w044284 (w576648 hB hu)
  have pb := w044284 (w576648 hB' w619306)
  unfold w903466.w478944 at pu pb
  rw [hB.top, w109975] at pu
  rw [hB'.top, w597141, w106672] at pb
  refine ⟨(w885876 R.w224517 w091031 (w548221.smul θ _ w628128) w527512 (w266286 w905124 θ)).2 ?_,
    w548221.box _ w091031 _ (w548221.smul θ _ w628128)⟩
  rw [w903466.w659468, w903466.w659468]
  exact mul_le_mul_of_nonneg_left (by unfold w112213 w489722; linarith) θ.coe_nonneg

omit [W.IsDense] in
theorem w304570 {u : W.M.F} (hu : v050344 (w835325 p j 0 1) u) (θ : ℝ≥0) (i : ℕ) :
    w964890 (w112442 p j 0 1 ∪ w112442 p j (2 * i + 2) (2 * i + 3)) (w964575 j θ u i) := by
  have C := (w070183 (X := W.M.F) (w112442 p j 0 1 ∪ w112442 p j (2 * i + 2) (2 * i + 3))).1
  exact C.box _ ((hu.w658189 (w928487 (by omega)).v616128).mono Finset.subset_union_left) _
    (C.smul θ _ (w362617 (w928487 (by omega)) (w928487 (by omega))
      (w288986 (by omega))))

theorem v645221 (D : v873289 W) (hp : 3 ≤ p) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, w485894 p (γ i))
    (hγ' : ∀ i, w485894 p (γ' i)) (θ : ℝ≥0) {u ξ : W.M.F} (hu : v050344 (w835325 p j 0 1) u)
    (w305471 : w623087 (w106172 W j) u (w901719 D (j + 1) γ (w694725 p j 0) ⊞₂ w901719 D (j + 1) γ' (w694725 p j 1)))
    (hξ : ξ = w901719 D (j + 1) (γ - fun _ _ => θ) (w694725 p j 0) ⊞₂
      w901719 D (j + 1) (γ' - fun _ _ => θ) (w694725 p j 1)) :
    ∃ C : ℝ, ∀ m N : ℕ, ∃ r, 0 ≤ r ∧
      w225675 (w199037 (fun i => w964575 j θ u (m + i)) N) ^ 2 + r ^ 2 ≤ w225675 ξ ^ 2 + C / (N + 1) ∧
      ∀ x, w964890 (w112442 p j 0 1) x →
        w831518 (w106172 W j) x ξ ≤ dist x (w199037 (fun i => w964575 j θ u (m + i)) N) + r + √(C / (N + 1)) := by
  have w269027 := w183347 (p := p) (j := j) zero_ne_one
  have hU := (w928487 (p := p) (j := j) zero_ne_one).w405995
  have hs : ∀ {g : ℕ → ℝ → ℝ≥0}, (∀ i, w485894 p (g i)) →
      (∀ i, w485894 p ((g - fun _ _ => θ : ℕ → ℝ → ℝ≥0) i)) ∧
        ∀ i, w485894 p ((g ⊓ fun _ _ => θ : ℕ → ℝ → ℝ≥0) i) :=
    fun h => ⟨fun i => (h i).v121055 measurable_const, fun i => (h i).min measurable_const⟩
  obtain ⟨hα, hβ⟩ := hs hγ
  obtain ⟨hα', hβ'⟩ := hs hγ'
  have h1 : ∀ i, w485894 p ((fun _ => 1 : ℕ → ℝ → ℝ≥0) i) := fun _ => w485894.const 1
  have w278384 := (w419344 (n := j + 1) D hγ θ).w668941 (w419344 (n := j + 1) D hγ' θ)
  have w262441 := w165895 (j := j) D (γ ⊓ fun _ _ => θ) (γ' ⊓ fun _ _ => θ) 0 1
  set w892880 := w668941 (w750049 (n := j + 1) D (γ ⊓ fun _ _ => θ)) (w750049 D (γ' ⊓ fun _ _ => θ)) with w006910
  have hb : w901719 D (j + 1) γ (w694725 p j 0) ⊞₂ w901719 D (j + 1) γ' (w694725 p j 1) =
      ξ ⊞₂ w892880 (w653931 p j 0 1) := by
    rw [hξ, w262441, ← (w543219 D hα hα' hβ hβ' hU).1]
    congr 2 <;> funext i μ <;> simp only [Pi.add_apply, Pi.sub_apply, Pi.inf_apply] <;>
      [rcases le_total (γ i μ) θ with h | h; rcases le_total (γ' i μ) θ with h | h] <;>
          simp [h, tsub_add_cancel_of_le, tsub_eq_zero_of_le]
  have w726785 : v050344 (w653931 p j 0 1) ξ := by
    rw [hξ, ← w165895]
    exact w297391 (w438213 D hα).eqv (w438213 D hα').eqv w269027.w405995
  have hip : θ * w530770 ξ (w851296 W (w653931 p j 0 1)) ≤ w530770 ξ (w892880 (w653931 p j 0 1)) := by
    rw [w632224 D, w262441, hξ, (w543219 D hα hα' h1 h1 hU).2, (w543219 D hα hα' hβ hβ' hU).2,
      (w625531 hα h1 0 (w288083 0).w405995).2.2, (w625531 hα' h1 0 (w288083 1).w405995).2.2,
      (w625531 hα hβ 0 (w288083 0).w405995).2.2, (w625531 hα' hβ' 0 (w288083 1).w405995).2.2]
    apply le_of_eq
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;>
        rw [← MeasureTheory.integral_const_mul] <;>
      congr 1 <;> funext μ <;> simp only [Pi.sub_apply, Pi.inf_apply]
    all_goals
      rcases le_total (γ i μ) θ with h | h <;> rcases le_total (γ' i μ) θ with h' | h' <;>
        simp [tsub_eq_zero_of_le, h, h', mul_comm]
  refine ⟨w225675 (w668941 (w750049 (n := j + 1) D ((fun _ _ => θ) - γ)) (w750049 D ((fun _ _ => θ) - γ'))
      (w653931 p j 0 1)) ^ 2, fun m N => ?_⟩
  obtain ⟨Ξ, w264715, R⟩ := w996925 W j (2 * (m + N) + 4)
  have B := w278384.w199037 w269027 (J := fun i => w112442 p j (2 * (m + i) + 2) (2 * (m + i) + 3))
    (w := fun i => w653931 p j (2 * (m + i) + 2) (2 * (m + i) + 3)) (fun i => w183347 (by omega))
    (fun i => w288986 (by omega)) (fun i i' h => w288986 (by omega)) w726785 hip N
  have w091031 : w560912.w746031 Ξ w264715 (ξ ⊞₂ w892880 (w653931 p j 0 1)) :=
    hb ▸ (w543049 R.w224517).box _ (R.w367966 D hγ (by omega)) _ (R.w367966 D hγ' (by omega))
  have hbf : v050344 (w835325 p j 0 1) (ξ ⊞₂ w892880 (w653931 p j 0 1)) := by
    rw [← hb, ← w165895]
    exact (w297391 (w438213 D hγ).eqv (w438213 D hγ').eqv w269027.w405995).mono (w960791 0 1)
  have w346028 : w623087 (w106172 W j) u (ξ ⊞₂ w892880 (w653931 p j 0 1)) := hb ▸ w305471
  let y : ℕ → W.M.F := fun i => if i ≤ N then (ξ ⊞₂ w892880 (w653931 p j 0 1)) ⊞₂ θ • w654201 W (w112442 p j 0 1 ∪
    w112442 p j (2 * (m + i) + 2) (2 * (m + i) + 3)) (w653931 p j 0 1)
      (w653931 p j (2 * (m + i) + 2) (2 * (m + i) + 3)) else 0
  let x : ℕ → W.M.F := fun i => if i ≤ N then w964575 j θ u (m + i) else 0
  have hxy : ∀ i, w623087 Ξ (x i) (y i) ∧ w560912.w746031 Ξ w264715 (y i) := fun i => by
    by_cases hi : i ≤ N
    · simp only [x, y, if_pos hi]
      exact R.w380995 hp ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega⟩ hu hbf w091031 w346028 θ
    · simp only [x, y, if_neg hi]
      exact ⟨w269777 _ _, (w543049 R.w224517).zero⟩
  have w375998 := w778117 R.w224517 (fun i => (hxy i).2) (fun i => (hxy i).1) N
  have ex : w199037 x N = w199037 (fun i => w964575 j θ u (m + i)) N := w632751 fun i hi => if_pos hi
  have w445233 := w632751 (u := y) (N := N) fun i hi => if_pos hi
  rw [ex] at w375998
  rw [← w445233] at B
  refine ⟨w831518 Ξ (w199037 (fun i => w964575 j θ u (m + i)) N) (w199037 y N), w794165 _ _ _,
    by nlinarith [B.1, w375998], ?_⟩
  intro z hz
  have w293047 : w964890 (w112442 p j 0 1) ξ := w726785.w658189 w269027.v616128
  have e2 : w831518 (w106172 W j) z ξ = w831518 Ξ z ξ :=
    (R.two 0 (by omega) 1 (by omega) zero_ne_one z ξ hz w293047).symm
  have w874698 := Real.abs_le_sqrt B.2
  rw [abs_of_nonneg dist_nonneg] at w874698
  linarith [w436754 Ξ z (w199037 (fun i => w964575 j θ u (m + i)) N) ξ,
    w436754 Ξ (w199037 (fun i => w964575 j θ u (m + i)) N) (w199037 y N) ξ,
    w710531 Ξ z (w199037 (fun i => w964575 j θ u (m + i)) N), w710531 Ξ (w199037 y N) ξ]

end w357961.w534253.w357961.w080701.w352282
