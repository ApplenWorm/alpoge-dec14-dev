module
public import P.M45971
public import P.M74183
public import P.M39734

@[expose] public section

noncomputable section
open scoped BigOperators
namespace w883580.Field
open w357961 w080701

section Digits
variable {D : Type} [Fintype D]

def w035907 (w255117 : ℕ) {q : ℕ} (x : w778835 D q) : w778835 D w255117 := fun j => (((x j).val : ℕ) : ZMod w255117)

def w625435 (w255117 v' : ℕ) {q : ℕ} (x : w778835 D q) : D → ZMod v' := fun j => (((x j).val / w255117 : ℕ) : ZMod v')

def w645413 (m0 M : ℕ) {q : ℕ} (x : w778835 D q) : w778835 D M :=
  fun j => ((((x j).val % (m0 * M)) / m0 : ℕ) : ZMod M)

def w521362 (m0 M v : ℕ) {q : ℕ} (x : w778835 D q) : (D → ZMod v) × w778835 D m0 :=
  (fun j => (((x j).val / (m0 * M) : ℕ) : ZMod v), fun j => (((x j).val : ℕ) : ZMod m0))

def w050270 (m0 M v₁ w255117 : ℕ) {q : ℕ} (x : w778835 D q) : (D → ZMod v₁) × w778835 D m0 :=
  (fun j => ((((w035907 w255117 x) j).val / (m0 * M) : ℕ) : ZMod v₁), fun j => (((x j).val : ℕ) : ZMod m0))

end Digits

section Shift
variable {O : Type} [CommRing O] {D : Type} [Fintype D]

def w945806 (b : Module.Basis D ℤ O) (m0 M : ℕ) {v : ℕ} (r : (D → ZMod v) × w778835 D m0) : O :=
  ∑ j, ((((r.1 j).val * (m0 * M) + (r.2 j).val : ℕ) : ℤ) • b j)

def w446872 (b : Module.Basis D ℤ O) (m0 M v₁ : ℕ) {v : ℕ} (r : (D → ZMod v) × w778835 D m0) : O :=
  ∑ j, (((((r.1 j).val % v₁) * (m0 * M) + (r.2 j).val : ℕ) : ℤ) • b j)

end Shift

namespace w685983

theorem w794053 (D : Type) [Fintype D] [DecidableEq D] {q : ℕ} (w255117 v' : ℕ) [NeZero q] [NeZero w255117] [NeZero v']
    (hq : q = w255117 * v') : Function.Bijective (fun x : w778835 D q => (w035907 w255117 x, w625435 w255117 v' x)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  have w004919 : 0 < w255117 := Nat.pos_of_ne_zero (NeZero.ne w255117)
  refine ⟨fun x y h => ?_, ?_⟩
  · funext j
    apply ZMod.val_injective
    have h1 : (((x j).val : ℕ) : ZMod w255117) = (((y j).val : ℕ) : ZMod w255117) := congrFun (congrArg Prod.fst h) j
    have h2 : (((x j).val / w255117 : ℕ) : ZMod v') = (((y j).val / w255117 : ℕ) : ZMod v') :=
      congrFun (congrArg Prod.snd h) j
    have e1 := w876876 h1
    have e2 := w876876 h2
    have hl : ∀ z : ZMod q, z.val < w255117 * v' := fun z => hq ▸ ZMod.val_lt z
    rw [Nat.mod_eq_of_lt (v285771 w004919 (hl (x j))),
      Nat.mod_eq_of_lt (v285771 w004919 (hl (y j)))] at e2
    exact w106446 e1 e2
  · simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, mul_pow, hq]

theorem w973844 (D : Type) [Fintype D] [DecidableEq D] {q : ℕ} (m0 M v : ℕ) [NeZero q] [NeZero m0] [NeZero M]
    [NeZero v] (hq : q = m0 * M * v) :
    Function.Bijective (fun x : w778835 D q => (w645413 m0 M x, w521362 m0 M v x)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  have hm0 : 0 < m0 := Nat.pos_of_ne_zero (NeZero.ne m0)
  have w976298 : 0 < m0 * M := Nat.mul_pos hm0 (Nat.pos_of_ne_zero (NeZero.ne M))
  have hb : ∀ a : ℕ, a % (m0 * M) / m0 < M := fun a => v285771 hm0 (Nat.mod_lt a w976298)
  have hc : ∀ z : ZMod q, z.val / (m0 * M) < v := fun z => v285771 w976298 (hq ▸ ZMod.val_lt z)
  refine ⟨fun x y h => ?_, ?_⟩
  · funext j
    apply ZMod.val_injective
    have h1 : (((x j).val % (m0 * M) / m0 : ℕ) : ZMod M) = (((y j).val % (m0 * M) / m0 : ℕ) : ZMod M) :=
      congrFun (congrArg Prod.fst h) j
    have h2 : (((x j).val / (m0 * M) : ℕ) : ZMod v) = (((y j).val / (m0 * M) : ℕ) : ZMod v) :=
      congrFun (congrArg (fun p => p.2.1) h) j
    have h3 : (((x j).val : ℕ) : ZMod m0) = (((y j).val : ℕ) : ZMod m0) :=
      congrFun (congrArg (fun p => p.2.2) h) j
    have e1 := w876876 h1
    have e2 := w876876 h2
    have w694113 := w876876 h3
    rw [Nat.mod_eq_of_lt (hb _), Nat.mod_eq_of_lt (hb _)] at e1
    rw [Nat.mod_eq_of_lt (hc _), Nat.mod_eq_of_lt (hc _)] at e2
    refine w106446 (k := m0 * M) (w106446 (k := m0) ?_ e1) e2
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right m0 M), Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right m0 M)]
    exact w694113
  · simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, mul_pow, hq]
    ring

theorem w526896 (D : Type) [Fintype D] [DecidableEq D] {q w255117 : ℕ} (m0 M v₁ v' : ℕ) [NeZero q] [NeZero w255117]
    [NeZero m0] [NeZero M] [NeZero v₁] [NeZero v'] (hA : w255117 = m0 * M * v₁) (hq : q = w255117 * v') :
    Function.Bijective (fun x : w778835 D q => (w645413 m0 M x, w050270 m0 M v₁ w255117 x, w625435 w255117 v' x)) := by
  subst hA hq
  rw [Fintype.bijective_iff_injective_and_card]
  have hm0 : 0 < m0 := Nat.pos_of_ne_zero (NeZero.ne m0)
  have w976298 : 0 < m0 * M := Nat.mul_pos hm0 (Nat.pos_of_ne_zero (NeZero.ne M))
  have w004919 : 0 < m0 * M * v₁ := Nat.mul_pos w976298 (Nat.pos_of_ne_zero (NeZero.ne v₁))
  have hb : ∀ a : ℕ, a % (m0 * M) / m0 < M := fun a => v285771 hm0 (Nat.mod_lt a w976298)
  have hc : ∀ a : ℕ, a % (m0 * M * v₁) / (m0 * M) < v₁ := fun a => v285771 w976298 (Nat.mod_lt a w004919)
  have ht : ∀ z : ZMod (m0 * M * v₁ * v'), z.val / (m0 * M * v₁) < v' := fun z =>
    v285771 w004919 (ZMod.val_lt z)
  refine ⟨fun x y h => ?_, ?_⟩
  · funext j
    apply ZMod.val_injective
    have h1 : (((x j).val % (m0 * M) / m0 : ℕ) : ZMod M) = (((y j).val % (m0 * M) / m0 : ℕ) : ZMod M) :=
      congrFun (congrArg Prod.fst h) j
    have h2 : (((((x j).val : ℕ) : ZMod (m0 * M * v₁)).val / (m0 * M) : ℕ) : ZMod v₁) =
        (((((y j).val : ℕ) : ZMod (m0 * M * v₁)).val / (m0 * M) : ℕ) : ZMod v₁) :=
      congrFun (congrArg (fun p => p.2.1.1) h) j
    have h3 : (((x j).val : ℕ) : ZMod m0) = (((y j).val : ℕ) : ZMod m0) :=
      congrFun (congrArg (fun p => p.2.1.2) h) j
    have h4 : (((x j).val / (m0 * M * v₁) : ℕ) : ZMod v') = (((y j).val / (m0 * M * v₁) : ℕ) : ZMod v') :=
      congrFun (congrArg (fun p => p.2.2) h) j
    have e1 := w876876 h1
    have e2 := w876876 h2
    have w694113 := w876876 h3
    have w033666 := w876876 h4
    rw [Nat.mod_eq_of_lt (hb _), Nat.mod_eq_of_lt (hb _)] at e1
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (hc _), Nat.mod_eq_of_lt (hc _)] at e2
    rw [Nat.mod_eq_of_lt (ht _), Nat.mod_eq_of_lt (ht _)] at w033666
    have w110546 : m0 ∣ m0 * M := Nat.dvd_mul_right m0 M
    have w469865 : m0 * M ∣ m0 * M * v₁ := Nat.dvd_mul_right (m0 * M) v₁
    have w574061 : (x j).val % (m0 * M) = (y j).val % (m0 * M) := by
      refine w106446 (k := m0) ?_ e1
      rw [Nat.mod_mod_of_dvd _ w110546, Nat.mod_mod_of_dvd _ w110546]
      exact w694113
    have w727708 : (x j).val % (m0 * M * v₁) = (y j).val % (m0 * M * v₁) := by
      refine w106446 (k := m0 * M) ?_ e2
      rw [Nat.mod_mod_of_dvd _ w469865, Nat.mod_mod_of_dvd _ w469865]
      exact w574061
    exact w106446 w727708 w033666
  · simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, mul_pow]
    ring

end w685983

section Laws
variable {D : Type} [Fintype D] [DecidableEq D] {m0 M v₁ v' w255117 q : ℕ} [NeZero m0] [NeZero M] [NeZero v₁]
  [NeZero v'] [NeZero w255117] [NeZero q]

theorem w338871 (hA : w255117 = m0 * M * v₁) (hq : q = w255117 * v') :
    Setoid.ker (w521362 m0 M (v₁ * v') : w778835 D q → _) =
      Setoid.ker (fun x : w778835 D q => (w050270 m0 M v₁ w255117 x, w625435 w255117 v' x)) := by
  subst hA hq
  have hm0 : 0 < m0 := Nat.pos_of_ne_zero (NeZero.ne m0)
  have w976298 : 0 < m0 * M := Nat.mul_pos hm0 (Nat.pos_of_ne_zero (NeZero.ne M))
  have w004919 : 0 < m0 * M * v₁ := Nat.mul_pos w976298 (Nat.pos_of_ne_zero (NeZero.ne v₁))
  have key : ∀ a b : ℕ, a < m0 * M * v₁ * v' → b < m0 * M * v₁ * v' →
      ((((a / (m0 * M) : ℕ) : ZMod (v₁ * v')) = ((b / (m0 * M) : ℕ) : ZMod (v₁ * v'))) ↔
      (((((a : ZMod (m0 * M * v₁)).val / (m0 * M) : ℕ) : ZMod v₁) =
          (((b : ZMod (m0 * M * v₁)).val / (m0 * M) : ℕ) : ZMod v₁)) ∧
        (((a / (m0 * M * v₁) : ℕ) : ZMod v') = ((b / (m0 * M * v₁) : ℕ) : ZMod v')))) := by
    intro a b ha hb
    have hu : ∀ c, c < m0 * M * v₁ * v' → c / (m0 * M) < v₁ * v' := fun c hc =>
      w685983.v285771 w976298 (lt_of_lt_of_eq hc (by ring))
    have ht : ∀ c, c < m0 * M * v₁ * v' → c / (m0 * M) / v₁ < v' := fun c hc => by
      rw [Nat.div_div_eq_div_mul]
      exact w685983.v285771 w004919 hc
    simp only [ZMod.natCast_eq_natCast_iff', ZMod.val_natCast]
    rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self, Nat.mod_mod, Nat.mod_mod,
      ← Nat.div_div_eq_div_mul a (m0 * M) v₁, ← Nat.div_div_eq_div_mul b (m0 * M) v₁,
      Nat.mod_eq_of_lt (hu a ha), Nat.mod_eq_of_lt (hu b hb), Nat.mod_eq_of_lt (ht a ha),
      Nat.mod_eq_of_lt (ht b hb)]
    exact ⟨fun h => by rw [h]; exact ⟨rfl, rfl⟩, fun h => w685983.w106446 h.1 h.2⟩
  have w161593 : ∀ z : ZMod (m0 * M * v₁ * v'), z.val < m0 * M * v₁ * v' := fun z => ZMod.val_lt z
  refine Setoid.ext fun x y => ?_
  rw [Setoid.ker_def, Setoid.ker_def]
  constructor
  · intro h
    exact Prod.ext
      (Prod.ext (funext fun j => ((key _ _ (w161593 (x j)) (w161593 (y j))).1 (congrFun (congrArg Prod.fst h) j)).1)
        (funext fun j => congrFun (congrArg Prod.snd h) j))
      (funext fun j => ((key _ _ (w161593 (x j)) (w161593 (y j))).1 (congrFun (congrArg Prod.fst h) j)).2)
  · intro h
    exact Prod.ext (funext fun j => (key _ _ (w161593 (x j)) (w161593 (y j))).2
        ⟨congrFun (congrArg (fun p => p.1.1) h) j, congrFun (congrArg Prod.snd h) j⟩)
      (funext fun j => congrFun (congrArg (fun p => p.1.2) h) j)

theorem w790740 (hA : w255117 = m0 * M * v₁) (hq : q = w255117 * v') {X : w131897 → w778835 D q} (hX : w369767 X) :
    w369767 (v908891 (fun ω => w035907 w255117 (X ω)) (fun ω => w625435 w255117 v' (X ω))) := by
  exact w685983.w439253 hX (w685983.w794053 D w255117 v' hq)

theorem w966404 (hA : w255117 = m0 * M * v₁) (hq : q = w255117 * v') {X : w131897 → w778835 D q} (hX : w369767 X) :
    w369767 (v908891 (fun ω => w645413 m0 M (X ω)) (fun ω => w521362 m0 M (v₁ * v') (X ω))) := by
  exact w685983.w439253 hX (w685983.w973844 D m0 M (v₁ * v') (by rw [hq, hA]; ring))

theorem w675494 (hA : w255117 = m0 * M * v₁) (hq : q = w255117 * v') {X : w131897 → w778835 D q} (hX : w369767 X) :
    w369767 (v908891 (fun ω => w645413 m0 M (X ω)) (fun ω => w050270 m0 M v₁ w255117 (X ω))) := by
  have h3 := w685983.w439253 hX (w685983.w526896 D m0 M v₁ v' hA hq)
  exact w063112.w812984 (w685983.w439253 h3 (Equiv.prodAssoc _ _ _).symm.bijective)

theorem w381803 (hA : w255117 = m0 * M * v₁) (hq : q = w255117 * v') {X : w131897 → w778835 D q} (hX : w369767 X) :
    w369767 (fun ω => (w645413 m0 M (X ω), w050270 m0 M v₁ w255117 (X ω), w625435 w255117 v' (X ω))) := by
  exact w685983.w439253 hX (w685983.w526896 D m0 M v₁ v' hA hq)

variable {O : Type} [CommRing O]

theorem w422874 (hA : w255117 = m0 * M * v₁) (hq : q = w255117 * v') (b : Module.Basis D ℤ O) (x : w778835 D q) :
    w136914 b x = (m0 : O) * w136914 b (w645413 m0 M x) + w945806 b m0 M (w521362 m0 M (v₁ * v') x) := by
  subst hA hq
  have hm0 : 0 < m0 := Nat.pos_of_ne_zero (NeZero.ne m0)
  have w976298 : 0 < m0 * M := Nat.mul_pos hm0 (Nat.pos_of_ne_zero (NeZero.ne M))
  unfold w136914 w945806
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : (x j).val = m0 * (w645413 m0 M x j).val +
      (((w521362 m0 M (v₁ * v') x).1 j).val * (m0 * M) + ((w521362 m0 M (v₁ * v') x).2 j).val) := by
    simp only [w645413, w521362, ZMod.val_natCast]
    rw [Nat.mod_eq_of_lt (w685983.v285771 hm0 (Nat.mod_lt _ w976298)),
      Nat.mod_eq_of_lt (w685983.v285771 w976298 (lt_of_lt_of_eq (ZMod.val_lt (x j)) (by ring)))]
    exact w685983.w083494 m0 M _
  rw [e]
  simp only [zsmul_eq_mul]
  push_cast
  ring

theorem w466913 (hA : w255117 = m0 * M * v₁) (hq : q = w255117 * v') (b : Module.Basis D ℤ O) (x : w778835 D q) :
    w136914 b (w035907 w255117 x) = (m0 : O) * w136914 b (w645413 m0 M x) + w446872 b m0 M v₁ (w521362 m0 M (v₁ * v') x) := by
  subst hA hq
  have hm0 : 0 < m0 := Nat.pos_of_ne_zero (NeZero.ne m0)
  have w976298 : 0 < m0 * M := Nat.mul_pos hm0 (Nat.pos_of_ne_zero (NeZero.ne M))
  unfold w136914 w446872
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : (w035907 (m0 * M * v₁) x j).val = m0 * (w645413 m0 M x j).val +
      (((w521362 m0 M (v₁ * v') x).1 j).val % v₁ * (m0 * M) + ((w521362 m0 M (v₁ * v') x).2 j).val) := by
    simp only [w035907, w645413, w521362, ZMod.val_natCast]
    rw [Nat.mod_eq_of_lt (w685983.v285771 hm0 (Nat.mod_lt _ w976298)),
      Nat.mod_eq_of_lt (w685983.v285771 w976298 (lt_of_lt_of_eq (ZMod.val_lt (x j)) (by ring)))]
    exact w685983.w061855 m0 M v₁ _
  rw [e]
  simp only [zsmul_eq_mul]
  push_cast
  ring

theorem w616145 (hA : w255117 = m0 * M * v₁) (hq : q = w255117 * v') (b : Module.Basis D ℤ O) (x : w778835 D q) :
    w136914 b (w035907 w255117 x) = (m0 : O) * w136914 b (w645413 m0 M x) + w945806 b m0 M (w050270 m0 M v₁ w255117 x) := by
  subst hA hq
  have hm0 : 0 < m0 := Nat.pos_of_ne_zero (NeZero.ne m0)
  have w976298 : 0 < m0 * M := Nat.mul_pos hm0 (Nat.pos_of_ne_zero (NeZero.ne M))
  have w004919 : 0 < m0 * M * v₁ := Nat.mul_pos w976298 (Nat.pos_of_ne_zero (NeZero.ne v₁))
  unfold w136914 w945806
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : (w035907 (m0 * M * v₁) x j).val = m0 * (w645413 m0 M x j).val +
      (((w050270 m0 M v₁ (m0 * M * v₁) x).1 j).val * (m0 * M) + ((w050270 m0 M v₁ (m0 * M * v₁) x).2 j).val) := by
    simp only [w035907, w645413, w050270, ZMod.val_natCast]
    rw [Nat.mod_eq_of_lt (w685983.v285771 hm0 (Nat.mod_lt _ w976298)),
      Nat.mod_eq_of_lt (w685983.v285771 w976298 (Nat.mod_lt _ w004919))]
    have h := w685983.w083494 m0 M ((x j).val % (m0 * M * v₁))
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right (m0 * M) v₁),
      Nat.mod_mod_of_dvd _ ((Nat.dvd_mul_right m0 M).mul_right v₁)] at h
    exact h
  rw [e]
  simp only [zsmul_eq_mul]
  push_cast
  ring

end Laws

section w480386
variable {D : Type} [Fintype D] [DecidableEq D] {ι : Type} [Fintype ι] [DecidableEq ι] {m0 v₁ q : ℕ}
  {M v' w255117 : ι → ℕ} [NeZero m0] [∀ k, NeZero (M k)] [NeZero v₁] [∀ k, NeZero (v' k)] [∀ k, NeZero (w255117 k)]
  [NeZero q]

theorem w122653 (hA : ∀ k, w255117 k = m0 * M k * v₁) (hq : ∀ k, q = w255117 k * v' k) {X : ι → w131897 → w778835 D q}
    (hX : w369767 (fun ω k => X k ω)) :
    w369767 (fun ω (k : ι) => ((w035907 (w255117 k) (X k ω), w625435 (w255117 k) (v' k) (X k ω)) :
      w778835 D (w255117 k) × (D → ZMod (v' k)))) := by
  exact w685983.w439253 hX
    (Equiv.piCongrRight fun k => Equiv.ofBijective _ (w685983.w794053 D (w255117 k) (v' k) (hq k))).bijective

theorem w978678 (hA : ∀ k, w255117 k = m0 * M k * v₁) (hq : ∀ k, q = w255117 k * v' k) {X : ι → w131897 → w778835 D q}
    (hX : w369767 (fun ω k => X k ω)) :
    w369767 (fun ω (k : ι) => ((w645413 m0 (M k) (X k ω), w521362 m0 (M k) (v₁ * v' k) (X k ω)) :
      w778835 D (M k) × ((D → ZMod (v₁ * v' k)) × w778835 D m0))) := by
  exact w685983.w439253 hX
    (Equiv.piCongrRight fun k => Equiv.ofBijective _ (w685983.w973844 D m0 (M k) (v₁ * v' k) (by rw [hq k, hA k]; ring))).bijective

end w480386

end w883580.Field
