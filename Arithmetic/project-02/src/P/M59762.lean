module
public import P.M29027

@[expose] public section

noncomputable section
namespace w439130.w250134.w274735
variable {p : ℕ} [Fact p.Prime] {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

@[simp] theorem w035473 : (w011960 0 : w274735 p R) = 0 :=
  w493805 (by simp) (by simp)

theorem w136325 (a b : R) : (w011960 (a + b) : w274735 p R) = w011960 a + w011960 b :=
  w493805 (by simp) (by rw [w815689]; simp)

theorem w550524 (a : R) : (w011960 (-a) : w274735 p R) = -w011960 a := by
  rw [eq_neg_iff_add_eq_zero, ← w136325, neg_add_cancel, w035473]

theorem w732777 {a : R} : (w011960 a : w274735 p R) = 0 ↔ a = 0 :=
  ⟨fun h => by simpa using congrArg w934332 h, fun h => h ▸ w035473⟩

theorem w292357 (u : w274735 p R) (a : R) : w934332 (u + w011960 a) = w934332 u + a := by
  rw [w815689]; simp

theorem w491840 (u : w274735 p R) :
    w934332 (-u) = -w934332 u - v978183 p (w038842 u) (-w038842 u) := by
  have h := w815689 u (-u)
  rw [add_neg_cancel, w441189, map_neg] at h
  linear_combination -h

theorem w655530 {u : w274735 p R} (h : w038842 u = 0) : u = w011960 (w934332 u) :=
  w493805 (by simp [h]) (by simp)

theorem w797629 (u : w274735 p R) : w742607 (w038842 u) + w011960 (w934332 u) = u :=
  w493805 (by simp) (by rw [w292357]; simp)

@[simp] theorem w079267 : (w742607 1 : w274735 p R) = 1 :=
  w493805 (by simp) (by simp)

theorem w871890 (a b : R) : (w742607 (a * b) : w274735 p R) = w742607 a * w742607 b :=
  w493805 (by simp) (by rw [w777096]; simp)

theorem w956518 (a : R) (n : ℕ) : (w742607 (a ^ n) : w274735 p R) = w742607 a ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, w871890, ih, pow_succ]

theorem w211491 {u : w274735 p R} (h : w934332 u = 0) : u = w742607 (w038842 u) :=
  w493805 (by simp) (by simp [h])

theorem w765145 : Function.Surjective (trunc : WittVector p R → w274735 p R) :=
  WittVector.truncate_surjective p 2 R

section CharP
variable [CharP R p]

theorem w157267 (u : w274735 p R) (a : R) : u * w011960 a = w011960 (w038842 u ^ p * a) :=
  w493805 (by simp) (by simp [w576786, zero_pow (Fact.out : p.Prime).ne_zero])

theorem w780401 (a b : R) : (w011960 a * w011960 b : w274735 p R) = 0 := by
  rw [w157267]; simp [zero_pow (Fact.out : p.Prime).ne_zero]

private theorem w839391 (c : R) :
    (1 + w011960 c : w274735 p R) * (1 - w011960 c) = 1 := by
  calc (1 + w011960 c : w274735 p R) * (1 - w011960 c) = 1 - w011960 c * w011960 c := by ring
    _ = 1 := by rw [w780401, sub_zero]

theorem v176407 {u : w274735 p R} : IsUnit u ↔ IsUnit (w038842 u) := by
  refine ⟨fun h => h.map w038842, fun h => ?_⟩
  obtain ⟨b, hb⟩ : ∃ b, w038842 u * b = 1 := ⟨_, h.mul_val_inv⟩
  have h0 : w038842 (u * w742607 b) = 1 := by simp [hb]
  have key : IsUnit (u * w742607 b) := by
    rw [← w797629 (u * w742607 b), h0, w079267]
    exact IsUnit.of_mul_eq_one _ (w839391 _)
  exact isUnit_of_mul_isUnit_left key

end CharP

def v878620 (f : R →+* S) : w274735 p R →+* w274735 p S where
  toFun u := w198492 (f (w038842 u)) (f (w934332 u))
  map_one' := by exact w493805 (by simp) (by simp)
  map_mul' := by exact fun x y => w493805 (by simp) (by simp [w777096])
  map_zero' := by exact w493805 (by simp) (by simp)
  map_add' := by exact fun x y => w493805 (by simp) (by simp [w815689, w339130])

@[simp] theorem w221799 (f : R →+* S) (u : w274735 p R) : w038842 (v878620 f u) = f (w038842 u) :=
  w645122 _ _

@[simp] theorem w068687 (f : R →+* S) (u : w274735 p R) : w934332 (v878620 f u) = f (w934332 u) :=
  w328889 _ _

@[simp] theorem w409522 (f : R →+* S) (a : R) : v878620 f (w742607 a : w274735 p R) = w742607 (f a) :=
  w493805 (by simp) (by simp)

@[simp] theorem w109436 (f : R →+* S) (a : R) : v878620 f (w011960 a : w274735 p R) = w011960 (f a) :=
  w493805 (by simp) (by simp)

theorem w555919 (f : R →+* S) (w : WittVector p R) : v878620 f (trunc w) = trunc (WittVector.map f w) :=
  w493805 (by simp) (by simp)

theorem w222059 (g : S →+* T) (f : R →+* S) :
    (v878620 g : w274735 p S →+* w274735 p T).comp (v878620 f) = v878620 (g.comp f) :=
  RingHom.ext fun u => w493805 (by simp) (by simp)

theorem w301981 (f : R →+* S) :
    (w038842 : w274735 p S →+* S).comp (v878620 f) = f.comp w038842 :=
  RingHom.ext fun u => by simp

end w439130.w250134.w274735
