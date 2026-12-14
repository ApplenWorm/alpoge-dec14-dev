import P.M19389
import P.M97292
import P.M71539
import P.M50401

section

open Filter
open scoped NNReal BigOperators

noncomputable section

namespace w439130.w906888.w565755.v249888

open w357961 w357961.w075803 w903466 w439130.w906888
open w357961.w560388 (w623087 w287216 w816164)

namespace w166246

variable {p : ℕ} [Fact p.Prime]

open w416202

theorem w517262 {σ : Type} [DecidableEq σ] (α γ : σ) :
    w601374 α γ (0 : v608917 p) = 1 := by
  ext k l
  by_cases hk : k = α
  · subst hk
    simp [w601374, Matrix.one_apply, Pi.single_apply, eq_comm]
  · simp [w601374, Matrix.updateRow_ne hk]

theorem w636880 {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}
    (h : α ≠ γ) (i : ℕ)
    (t : (w080701.w702044 p)ˣ) :
    w601374 α γ ((p : v608917 p) ^ i) * Matrix.diagonal
        (Function.update 1 γ (WittVector.teichmuller p (t : w080701.w702044 p))) =
      Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (t : w080701.w702044 p))) *
        w601374 α γ ((p : v608917 p) ^ i * WittVector.teichmuller p (t : w080701.w702044 p)) := by
  ext k l
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hk : k = α
  · subst hk
    by_cases hl : l = γ
    · subst hl
      simp [w601374, h, mul_comm]
    · simp [w601374, Pi.single_apply, hl, h]
  · simp [w601374, Matrix.updateRow_ne hk, Matrix.one_apply, Function.update_apply]
    split_ifs <;> simp_all

theorem w306511 {σ : Type} [DecidableEq σ] (α γ : σ) (i : ℕ) :
    (w601374 α γ ((p : ℤ) ^ i)).map (Int.cast : ℤ → v608917 p) =
        w601374 α γ ((p : v608917 p) ^ i) := by
  ext k l
  by_cases hk : k = α
  · subst hk
    simp [w601374, Pi.single_apply]
  · simp [w601374, Matrix.updateRow_ne hk, Matrix.one_apply]

omit [Fact p.Prime] in
theorem w636528 {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} (h : α ≠ γ) (i : ℕ) {n : ℕ}
    (E : σ → w131897 → ZMod (p ^ n)) :
    (fun k ω => ∑ β, ((w601374 α γ ((p : ℤ) ^ i) k β : ℤ) : ZMod (p ^ n)) * E β ω) =
      Function.update E α fun ω => E α ω + (p : ZMod (p ^ n)) ^ i * 1 * E γ ω := by
  funext k ω
  by_cases hk : k = α
  · subst hk
    simp [w601374, Pi.single_apply, add_mul, Finset.sum_add_distrib]
  · simp [w601374, Matrix.one_apply, hk]

theorem w281562 {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ} [NeZero q]
    {E : σ → w131897 → ZMod q}
    (hE : w369767 fun ω k => E k ω) {α γ : σ} (h : α ≠ γ) (c : ZMod q) :
    w369767 fun ω k => Function.update E α (fun ω => E α ω + c * E γ ω) k ω := by
  let f : (σ → ZMod q) ≃ (σ → ZMod q) :=
    { toFun := fun g => Function.update g α (g α + c * g γ)
      invFun := fun g => Function.update g α (g α - c * g γ)
      left_inv := fun g => by
        funext k
        by_cases hk : k = α
        · subst hk
          simp [Ne.symm h]
        · simp [Function.update_apply, hk]
      right_inv := fun g => by
        funext k
        by_cases hk : k = α
        · subst hk
          simp [Ne.symm h]
        · simp [Function.update_apply, hk] }
  have e : (fun ω k => Function.update E α (fun ω => E α ω + c * E γ ω) k ω) = f ∘ fun ω k =>
      E k ω := by
    funext ω k
    by_cases hk : k = α
    · subst hk
      simp [f]
    · simp [f, hk]
  rw [e]
  exact hE.comp (w080701.w546029 f)

end w166246

open w166246 w416202 in
theorem w975893 : w166246 := by
  intro lim w253493 hTU p _ _ W n ζ ξ κ hn hp hex hR hT σ _ _ E a α γ i t w713276 hE w378092
  show ξ E (w601374 α γ ((p : v608917 p) ^ i * WittVector.teichmuller p t)) a = ζ E a
  have frame : ∀ c : v608917 p, w012146 (w601374 α γ c) := fun c =>
    w791816.w008069 _ (by rw [w414201 w713276]; exact isUnit_one)
  have hU := w281562 hE w713276 ((p : ZMod (p ^ n)) ^ i * 1)
  have sum := w636528 (p := p) w713276 i E
  have int : ξ E (w601374 α γ ((p : v608917 p) ^ i)) a = ζ E a := by
    have hU' := (congrArg (fun Z : σ → w131897 → ZMod (p ^ n) => w369767 fun ω k => Z k ω) sum).mpr hU
    have pull := hR.pull E (w601374 α γ ((p : ℤ) ^ i)) 1 a hE hU'
        (w791816.w008069 1 (by simp))
    have e : 1 * (w601374 α γ ((p : ℤ) ^ i)).map (Int.cast : ℤ → v608917 p) =
        w601374 α γ ((p : v608917 p) ^ i) := by
      rw [Matrix.one_mul, w306511]
    exact (congrArg (fun M => ξ E M a) e).symm.trans <| pull.symm.trans <|
      (congrArg (fun Z => ξ Z 1 a) sum).trans <| (hR.base _ a hU).trans
          (hR.w381272 E a α γ i 1 w713276 hE w378092)
  by_cases ht : t = 0
  · subst ht
    have e : w601374 α γ ((p : v608917 p) ^ i * WittVector.teichmuller p 0) = 1 := by
      rw [WittVector.teichmuller_zero, mul_zero, w517262]
    exact (congrArg (fun M => ξ E M a) e).trans (hR.base E a hE)
  set u : (w080701.w702044 p)ˣ := Units.mk0 t ht
  have w753228 : WittVector.teichmuller p t = WittVector.teichmuller p (u : w080701.w702044 p) := rfl
  have diag : ∀ E' : σ → w131897 → ZMod (p ^ n), w369767 (fun ω k => E' k ω) →
      ξ E' (Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (u : w080701.w702044 p))))
          a = ζ E' a := by
    intro E' w745764
    have h := hTU lim p W n ζ ξ κ hn hp hex hR hT E' a
        (Function.update (1 : σ → (w080701.w702044 p)ˣ) γ u) w745764
    have e : (Matrix.diagonal fun k => WittVector.teichmuller p
        ((Function.update (1 : σ → (w080701.w702044 p)ˣ) γ u k : (w080701.w702044 p)ˣ) :
            w080701.w702044 p)) =
        Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (u : w080701.w702044 p))) := by
      congr 1
      funext k
      by_cases hk : k = γ
      · subst hk
        simp
      · simp [hk]
    exact (congrArg (fun M => ξ E' M a) e).symm.trans h
  have move := w253493 lim p W n ζ ξ κ hn hp hex hR hT _ a
      (w122698.w935803 γ u) diag E _ hE
    (frame ((p : v608917 p) ^ i * WittVector.teichmuller p (u : w080701.w702044 p)))
  have e : Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (u : w080701.w702044 p))) *
      w601374 α γ ((p : v608917 p) ^ i * WittVector.teichmuller p (u : w080701.w702044 p)) =
      w419834 γ u (w601374 α γ ((p : v608917 p) ^ i)) := by
    rw [← w636880 w713276 i u, w122698.w416043]
  obtain ⟨N, keep, tor⟩ := hR.w208618 E γ hE
  have h := tor (w601374 α γ ((p : v608917 p) ^ i)) a u (frame _)
  beta_reduce at h keep
  rw [int] at h
  rw [w753228]
  exact move.symm.trans <| (congrArg (fun M => ξ E M a) e).trans <| w721124.w666648
      lim N (keep a) _ h

end w439130.w906888.w565755.v249888

end

end

section

open scoped NNReal
noncomputable section
namespace w439130.w906888.w565755.v249888
open w357961 w439130.w906888

namespace w415993

variable {p : ℕ} [Fact p.Prime]

theorem w640085 {x : v608917 p} (hx : x.coeff 0 = 0) : (p : v608917 p) ∣ x := by
  have w441061 : x ∈ RingHom.ker (WittVector.constantCoeff : v608917 p →+* w080701.w702044 p) := by
    rw [RingHom.mem_ker, WittVector.constantCoeff_apply, hx]
  rwa [WittVector.ker_constantCoeff, Ideal.mem_span_singleton] at w441061

def w960689 {u : v608917 p} (hu : IsUnit u) : (w080701.w702044 p)ˣ :=
  (hu.map (WittVector.constantCoeff : v608917 p →+* w080701.w702044 p)).unit

theorem w847394 {u : v608917 p} (hu : IsUnit u) : (w960689 hu : w080701.w702044 p) =
    u.coeff 0 := by
  simp [w960689, WittVector.constantCoeff_apply]

def w972388 {u : v608917 p} (hu : IsUnit u) : v608917 p :=
  WittVector.teichmuller p (((w960689 hu)⁻¹ : (w080701.w702044 p)ˣ) : w080701.w702044 p) * u

theorem w574750 {u : v608917 p} (hu : IsUnit u) :
    WittVector.teichmuller p (w960689 hu : w080701.w702044 p) * w972388 hu = u := by
  rw [w972388, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]

theorem w442144 {u : v608917 p} (hu : IsUnit u) : (w972388 hu).coeff 0 = 1 := by
  rw [← WittVector.constantCoeff_apply, w972388, map_mul, WittVector.constantCoeff_apply,
    WittVector.teichmuller_coeff_zero, WittVector.constantCoeff_apply, ← w847394 hu,
        Units.inv_mul]

theorem w054044 {u : v608917 p} (hu : IsUnit u) : (p : v608917 p) ∣ w972388 hu - 1 := by
  apply w640085
  rw [← WittVector.constantCoeff_apply, map_sub, map_one, WittVector.constantCoeff_apply,
      w442144, sub_self]

theorem w588797 {u : v608917 p} (hu : IsUnit u) : IsUnit (w972388 hu) :=
  ((w960689 hu)⁻¹.isUnit.map (WittVector.teichmuller p)).mul hu

theorem w421785 {A σ : Type} [DecidableEq σ] [Fintype σ] {v : σ → v608917 p}
    (w573381 : ∀ α, (v α).coeff 0 = 1) {w : Matrix σ A (v608917 p)} (hw : w012146 w) :
             w012146 (Matrix.diagonal v * w) := by
  have hrows : (fun α l => ((Matrix.diagonal v * w) α l).coeff 0) = fun α l => (w α l).coeff 0 := by
    funext α l
    rw [Matrix.diagonal_mul, ← WittVector.constantCoeff_apply, map_mul,
        WittVector.constantCoeff_apply, w573381, one_mul,
      WittVector.constantCoeff_apply]
  unfold w012146
  rw [hrows]
  exact hw

end w415993

open w415993 in
theorem w491395 : w415993 := by
  intro w188591 w377618 w214514 w313416 p _ _ W n ζ ξ κ hn hp2 hex w796801 hT A σ _ _ _ Z w a u w512847 hw hu
  classical
  set t : σ → (w080701.w702044 p)ˣ := fun α => w960689 (hu α)
  set v : σ → v608917 p := fun α => w972388 (hu α)
  have w841431 : (Matrix.of fun α l => u α * w α l) =
      Matrix.diagonal (fun α => WittVector.teichmuller p (t α : w080701.w702044 p)) *
          (Matrix.diagonal v * w) := by
    ext α l
    rw [Matrix.of_apply, Matrix.diagonal_mul, Matrix.diagonal_mul, ← mul_assoc,
        w574750]
  have w909556 : IsUnit (Matrix.diagonal fun α =>
      WittVector.teichmuller p (t α : w080701.w702044 p)).det := by
    rw [Matrix.det_diagonal]
    exact IsUnit.prod_univ_iff.mpr fun α => (t α).isUnit.map (WittVector.teichmuller p)
  have w694277 : IsUnit (Matrix.diagonal v).det := by
    rw [Matrix.det_diagonal]
    exact IsUnit.prod_univ_iff.mpr fun α => w588797 (hu α)
  rw [w841431, w377618 w188591 p W n ζ ξ κ hn hp2 hex w796801 hT _ a w909556
      (fun E hE => w214514 w188591 p W n ζ ξ κ hn hp2 hex w796801 hT E a t hE) Z _ w512847
      (w421785 (fun α => w442144 (hu α)) hw),
    w377618 w188591 p W n ζ ξ κ hn hp2 hex w796801 hT _ a w694277
      (fun E hE => w313416 w188591 p W n ζ ξ κ hn hp2 hex w796801 hT E a v hE fun α =>
          w054044 (hu α)) Z w w512847 hw]

end w439130.w906888.w565755.v249888

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755.v249888
open w357961 w357961.w075803 w903466 w439130.w906888
open w357961.w560388 (v645707 w623087 w169362)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w080701.w630197 p} {n : ℕ}

def w370543 {A : Type} (r : A → v608917 p) : Matrix Unit A (v608917 p) := Matrix.of fun _ => r

end w439130.w906888.w565755.v249888

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755.v249888
open w357961 w357961.w075803 w903466 w439130.w906888
open w357961.w560388 (v645707 w623087 w169362)

def w002795 : Prop := w134372 fun ζ ξ κ => w970193 ζ ξ κ → ∀ l, w958844 ξ l →
    w230630 ξ l

def w685675 : Prop := w521680 → w134372 fun {p} _ _ _ {n} ζ ξ κ => w970193 ζ ξ κ →
  ∀ κ₁ l, w216828 ζ κ κ₁ l → ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (Z Z' : A → w131897 → ZMod (p ^ n)) (V : B → w131897 → ZMod (p ^ n)),
    w369767 (fun ω α => Sum.elim Z V α ω) → w369767 (fun ω α => Sum.elim Z' V α ω) →
    (∀ b, ∃ N, w849707 ζ ξ (Sum.elim Z V) (.inr b) N ∧
        w849707 ζ ξ (Sum.elim Z' V) (.inr b) N) →
    ∀ (b : B) (k : A) (c : ℕ) (t : w080701.w702044 p) (j : Fin n),
      dist (ξ (Sum.elim Z V) (w846462 b k c t) (Pi.single ((), j) 1))
        (ξ (Sum.elim Z' V) (w846462 b k c t) (Pi.single ((), j) 1)) ≤
            4 * l * √(w080701.H fun ω => Z k ω - Z' k ω)

end w439130.w906888.w565755.v249888

end

end

noncomputable section
namespace w439130.w906888.w565755.v249888
open w357961.w075803 w439130.w906888

def w452642 : Prop := w521680 → w327954 → w471180 → w685675 →
  w134372 fun ζ ξ κ => w970193 ζ ξ κ → ∀ κ₁ l, w216828 ζ κ κ₁ l → w958844 ξ l

end w439130.w906888.w565755.v249888

end

noncomputable section
namespace w439130.w906888.w565755.v249888
open w439130.w906888

theorem w343948 (digits : w327954) (w453110 : w471180) (leaf : w685675)
    (w370543 : w452642) (reduce : w002795) : w017632 := by
  intro lim p _ _ W n ζ ξ κ hn hp ex rule fr κ₁ l hz
  exact reduce p W n ζ ξ κ hn hp ex rule fr l
    (w370543 lim digits w453110 leaf p W n ζ ξ κ hn hp ex rule fr κ₁ l hz)

end w439130.w906888.w565755.v249888

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755.v249888
open w357961 w357961.w075803 w903466 w439130.w906888
open w357961.w560388 (v645707 w623087 w169362)

namespace w002795

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w080701.w630197 p} {n : ℕ} {ζ : w745122 W n}
  {ξ : w672285 W n} {κ : ℝ}

theorem w643245 (rule : w970193 ζ ξ κ) {l : ℝ≥0} (one : w958844 ξ l) {A σ : Type}
    [Fintype A]
    [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z Z' : A → w131897 → ZMod (p ^ n))
        (w : Matrix σ A (v608917 p))
    (w512847 : w369767 fun ω α => Z α ω) (hZ' : w369767 fun ω α => Z' α ω) (hw : w012146 w) (x : σ × Fin n) :
    dist (ξ Z w (Pi.single x 1)) (ξ Z' w (Pi.single x 1)) ≤
      4 * (l * n) * ∑ α, √(w080701.H fun ω => Z α ω - Z' α ω) := by
  let i : Unit ↪ σ := ⟨fun _ => x.1, fun _ _ _ => rfl⟩
  have w844061 : ∀ q : σ × Fin n, q.1 ∉ Set.range i → (Pi.single x 1 : σ × Fin n → ℝ≥0) q = 0 := by
    intro q hq
    have w713276 : q ≠ x := fun h => hq ⟨(), (congrArg Prod.fst h).symm⟩
    exact Pi.single_eq_of_ne w713276 1
  have restrict : (fun q : Unit × Fin n => (Pi.single x 1 : σ × Fin n → ℝ≥0) (i q.1, q.2)) =
      Pi.single ((), x.2) 1 := by
    funext q
    obtain ⟨⟨⟩, j⟩ := q
    show (Pi.single x 1 : σ × Fin n → ℝ≥0) (x.1, j) =
        (Pi.single ((), x.2) 1 : Unit × Fin n → ℝ≥0) ((), j)
    rw [Pi.single_apply, Pi.single_apply]
    exact if_congr (by simp [Prod.ext_iff]) rfl rfl
  have frame : w012146 (w.submatrix i id) := hw.comp i i.injective
  rw [rule.sub Z w i _ w512847 hw w844061, rule.sub Z' w i _ hZ' hw w844061, restrict]
  exact one Z Z' _ x.2 w512847 hZ' frame

theorem w492769 (rule : w970193 ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    (Y : A → w131897 → ZMod (p ^ n)) (w : Matrix σ A (v608917 p)) (hY : w369767 fun ω α => Y α ω)
    (hw : w012146 w) :
    ξ Y w 0 = (0 : ℝ≥0) • ξ Y w 0 := by
  have h := rule.smul Y w (0 : ℝ≥0) (0 : σ × Fin n → ℝ≥0) hY hw
  rwa [_root_.smul_zero] at h

theorem v591684 (rule : w970193 ζ ξ κ) {l : ℝ≥0} (one : w958844 ξ l) {A σ : Type}
    [Fintype A]
    [DecidableEq A] [Fintype σ] (Z Z' : A → w131897 → ZMod (p ^ n)) (w : Matrix σ A (v608917 p))
        (a : σ × Fin n → ℝ≥0)
    (w512847 : w369767 fun ω α => Z α ω) (hZ' : w369767 fun ω α => Z' α ω) (hw : w012146 w) :
    dist (ξ Z w a) (ξ Z' w a) ≤ 4 * (l * n * ∑ x, (a x : ℝ)) * ∑ α,
        √(w080701.H fun ω => Z α ω - Z' α ω) := by
  classical
  set S := ∑ α, √(w080701.H fun ω => Z α ω - Z' α ω)
  have key : ∀ s : Finset (σ × Fin n), dist (ξ Z w fun q => if q ∈ s then a q else 0)
      (ξ Z' w fun q => if q ∈ s then a q else 0) ≤ 4 * (l * n * ∑ x ∈ s, (a x : ℝ)) * S := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have e : (fun q : σ × Fin n => if q ∈ (∅ : Finset (σ × Fin n)) then a q else 0) = 0 := by
        funext q
        simp
      rw [e, w492769 rule Z w w512847 hw, w492769 rule Z' w hZ' hw, w903466.v039638]
      simp
    | insert x s hx ih =>
      have e : (fun q => if q ∈ insert x s then a q else 0) =
          a x • (Pi.single x 1 : σ × Fin n → ℝ≥0) + fun q => if q ∈ s then a q else 0 := by
        funext q
        by_cases h : q = x
        · subst h
          simp [hx]
        · simp [h]
      rw [e, rule.add Z w _ _ w512847 hw, rule.add Z' w _ _ hZ' hw, rule.smul Z w _ _ w512847 hw,
          rule.smul Z' w _ _ hZ' hw,
        Finset.sum_insert hx]
      refine (w903466.w933315 _ _ _ _).trans ?_
      rw [w903466.v039638]
      have h2 : (a x : ℝ) * dist (ξ Z w (Pi.single x 1)) (ξ Z' w (Pi.single x 1)) ≤
          a x * (4 * (l * n) * S) :=
        mul_le_mul_of_nonneg_left (w643245 rule one Z Z' w w512847 hZ' hw x) (a x).2
      nlinarith [h2, ih]
  have e : (fun q => if q ∈ (Finset.univ : Finset (σ × Fin n)) then a q else 0) = a := by
    funext q
    simp
  simpa [e] using key Finset.univ

end w002795

theorem w013370 : w002795 := by
  intro p _ _ W n ζ ξ κ _ _ _ _ rule l one A σ _ _ _ Z Z' w a w512847 hZ' hw
  exact w002795.v591684 rule one Z Z' w a w512847 hZ' hw

end w439130.w906888.w565755.v249888

end

end
