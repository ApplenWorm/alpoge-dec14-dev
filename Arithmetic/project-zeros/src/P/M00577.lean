module
public import P.M18644
public import P.M23717
public import P.M93186
public import P.M90152
public import P.M82914
public import P.M57454
public import P.M33499
public import P.M41881
public import P.M31794
public import P.M99073
public import P.M59003
public import P.M66395

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {r : ℕ}

def w931268 (ι : ℕ ↪ ℕ) (r : ℕ) : w131897 → Fin (r + 1) → ZMod (p ^ 1) :=
  fun ω l => w357546 ι (v663444 (l : ℕ) : w617383 p 0) ω

def w710052 (U : Set ℝ) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) (r : ℕ) (ℓ : OnePoint (ZMod p) → v617641)
    (s : OnePoint (w702044 p)) : W.M.F :=
  w497057 S 1 (v993865 r 1 (w868153 U)) (w931268 ι r) (ℓ (Function.invFun (v343061 (K := w702044 p) p) s)) ⊞₂
    ((r : ℝ≥0) / 2) • S.w379132 (w868153 U) lam ι 0 (r + 1)

variable {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ} {ℓ : OnePoint (ZMod p) → v617641}

omit [W.IsDense] in
theorem w511749 : v343061 (K := w702044 p) p ((0 : ZMod p) : OnePoint (ZMod p)) = ((0 : w702044 p) : OnePoint (w702044 p)) := by
  simp [v343061]

omit [W.IsDense] in
theorem w166739 : v343061 (K := w702044 p) p ((1 : ZMod p) : OnePoint (ZMod p)) = ((1 : w702044 p) : OnePoint (w702044 p)) := by
  simp [v343061]

omit [W.IsDense] in
theorem w312135 : v343061 (K := w702044 p) p (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty := rfl

omit [W.IsDense] in
theorem w911091 (s : OnePoint (ZMod p)) :
    w710052 S U lam ι r ℓ (v343061 (K := w702044 p) p s) = w204877.v749107 S U lam ι r (ℓ s) := by
  unfold w710052
  rw [Function.leftInverse_invFun (v343061 (K := w702044 p) p).injective s]
  rfl

theorem w986198 (hW : w883580.w356041) (hUo : IsOpen U) (hUI : U ⊆ v383305 p) (w112801 : v364617 p (w868153 U) lam)
    (hℓ : ∀ v, (ℓ v).v500975 p = v) : w182691 p (w710052 S U lam ι r ℓ) := by
  classical
  have hb := w204877.w100935 (r := r) hW hUo hUI
  refine ⟨fun s s' h => ?_, fun s => ?_⟩
  · rw [w911091, w911091]
    exact w204877.w852526 S hW hUo hUI w112801 (by rw [hℓ, hℓ]; exact h)
  · have hN : ({((0 : w702044 p) : OnePoint (w702044 p)), ((1 : w702044 p) : OnePoint (w702044 p)), OnePoint.infty} :
          Finset (OnePoint (w702044 p))) =
        ({((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty} :
          Finset (OnePoint (ZMod p))).map (v343061 (K := w702044 p) p) := by
      simp [Finset.map_insert, w511749, w166739, w312135]
    rw [hN, w911091]
    rw [w771558 (p := p) (z := w710052 S U lam ι r ℓ)
      (z' := fun w => w204877.v749107 S U lam ι r (ℓ (Function.invFun (v343061 (K := w702044 p) p) w)))
      (h := fun w hw => by
        obtain ⟨v, -, rfl⟩ := Finset.mem_map.1 hw
        rw [w911091, Function.leftInverse_invFun (v343061 (K := w702044 p) p).injective v])]
    have w339905 := (S.w358224 (ι := ι) w112801 0 (r + 1)).1.symm
    have e := w406516 (p := p)
      (N := ({((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty} :
        Finset (OnePoint (ZMod p))).map (v343061 (K := w702044 p) p))
      (z := fun w => w497057 S 1 (v993865 r 1 (w868153 U)) (w204877.v558972 ι r) (ℓ (Function.invFun (v343061 (K := w702044 p) p) w)))
      (s := v343061 (K := w702044 p) p s) w339905 (fun w _ => w204877.w415094 S hW hUo hUI w112801 _)
      (fun _ => (r : ℝ≥0) / 2)
    refine e.trans ?_
    have w254759 : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ ((1 : ZMod p) : OnePoint (ZMod p)) := by simp
    have h0 : ((0 : ZMod p) : OnePoint (ZMod p)) ∉ ({OnePoint.infty} : Finset (OnePoint (ZMod p))) := by simp
    have h1 : ((1 : ZMod p) : OnePoint (ZMod p)) ∉ ({OnePoint.infty} : Finset (OnePoint (ZMod p))) := by simp
    have h2 := w120711 S hW le_rfl (w204877.w885789 (ι := ι)) hUo hUI w112801 hb w204877.w773092
      w204877.w715242 w204877.w924767 w254759 h0 h1 ℓ hℓ s
    have w326185 : w398806 S U (v993865 r 1 (w868153 U)) (w204877.v558972 ι r) ((0 : ZMod p) : OnePoint (ZMod p))
        ((1 : ZMod p) : OnePoint (ZMod p)) ℓ = fun v => w497057 S 1 (v993865 r 1 (w868153 U)) (w204877.v558972 ι r) (ℓ v) := by
      funext v; unfold w398806; split_ifs <;> rfl
    rw [w326185] at h2
    have hc : ({((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty} :
        Finset (OnePoint (ZMod p))).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp
    show v812354 p {((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty}
      (fun v => w497057 S 1 (v993865 r 1 (w868153 U)) (w204877.v558972 ι r) (ℓ v)) s ⊞₂ _ = _
    rw [h2, Finset.card_singleton, Nat.cast_one, one_smul]
    simp only [Finset.sum_const, Finset.card_map, hc, nsmul_eq_mul, Nat.cast_ofNat]
    exact w204877.w488223 S hW hUo hUI w112801 _

theorem w478339 (hW : w883580.w356041) (hUo : IsOpen U) (hUI : U ⊆ v383305 p) (w112801 : v364617 p (w868153 U) lam)
    (hℓ : ∀ v, (ℓ v).v500975 p = v) (s : OnePoint (ZMod p)) :
    w225675 (w710052 S U lam ι r ℓ (v343061 (K := w702044 p) p s)) ^ 2 = (∑ i, w687699 r i ^ 2) * w025060 p (w868153 U) (w868153 U) := by
  rw [w911091]
  exact w204877.w077418 S hW hUo hUI w112801 _

theorem w451240 (hℓ : ∀ v, (ℓ v).v500975 p = v) {y : W.M.F}
    (hk : ∀ u v : OnePoint (ZMod p), u ≠ v →
      w560912.w746031 (w204877.v749107 S U lam ι r (ℓ u)) (w204877.v749107 S U lam ι r (ℓ v)) y) :
    w105516 (w710052 S U lam ι r ℓ) y := by
  unfold w105516
  rw [← w511749, ← w166739, ← w312135, w911091, w911091, w911091]
  exact ⟨hk _ _ (by simp), hk _ _ (by simp), hk _ _ (by simp)⟩

theorem w367087 (hW : w883580.w356041) (hUo : IsOpen U) (hUI : U ⊆ v383305 p) (w112801 : v364617 p (w868153 U) lam)
    (hℓ : ∀ v, (ℓ v).v500975 p = v) {a : w228079 r} (ha : w192414 1 a) (haU : ∀ i j, ∀ μ ∈ U, a i j μ = 0)
    (v : v617641) : w105516 (w710052 S U lam ι r ℓ) (w497057 S 1 a (w931268 ι r) v) :=
  w451240 S hℓ fun u w h =>
    w204877.w395697 S hW hUo hUI w112801 (by rw [hℓ, hℓ]; exact h) ha haU v

theorem w017915 (hW : w883580.w356041) (hUo : IsOpen U) (hUI : U ⊆ v383305 p) (w112801 : v364617 p (w868153 U) lam)
    (hℓ : ∀ v, (ℓ v).v500975 p = v) {y : W.M.F} (hy : (w036615.v114596 (w490805 (p ^ (0 + 1)) ι (r + 1))).w932892 W y) :
    w105516 (w710052 S U lam ι r ℓ) y :=
  w451240 S hℓ fun u w h =>
    w204877.w043260 S hW hUo hUI w112801 (by rw [hℓ, hℓ]; exact h) hy

end w920300.w047857
