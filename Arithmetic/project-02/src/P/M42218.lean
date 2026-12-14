module
public import P.M98458
public import P.M51820
public import P.M28838
public import P.M21930
public import P.M20434

@[expose] public section

noncomputable section

open w357961 w563048.V w655421 Polynomial IntermediateField Module w439130.w250134.w274735
open scoped WithZero Polynomial.Bivariate

namespace w439130.w250134

variable {s : w119141} {A : Type} [CommRing A] {p : ℕ} [Fact p.Prime]

def w281707.v139867 (x : w281707 p A) : A →+* w274735 p (w080701.w702044 p) := trunc.comp x

theorem w281707.w925993 (x : w281707 p A) : w038842.comp x.v139867 = x.v711957 := by
  ext a
  simp [w281707.v139867, w281707.v711957, WittVector.constantCoeff_apply]

theorem w856911 (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] :
    ∃ g : A →+* w274735 p (w499213 p A), (∀ a, w038842 (g a) = v545052 p a) ∧
      (∀ a, w934332 (g a) = w476218 p a) ∧
      ∀ x : w281707 p A, (v878620 (Pi.evalRingHom (fun _ => w080701.w702044 p) x)).comp g = x.v139867 := by
  let ev : w281707 p A → w274735 p (w499213 p A) →+* w274735 p (w080701.w702044 p) :=
    fun x => v878620 (Pi.evalRingHom (fun _ => w080701.w702044 p) x)
  have key : ∀ u v : w274735 p (w499213 p A), (∀ x, ev x u = ev x v) → u = v := by
    intro u v h
    refine w493805 (funext fun x => ?_) (funext fun x => ?_)
    · simpa [ev] using congrArg w038842 (h x)
    · simpa [ev] using congrArg w934332 (h x)
  let f : A → w274735 p (w499213 p A) := fun a => w198492 (v545052 p a) (w476218 p a)
  have hf : ∀ x a, ev x (f a) = trunc (x a) := fun x a =>
    w493805 (by simp [ev, f]) (by simp [ev, f, w476218])
  refine ⟨{ toFun := f
            map_one' := key _ _ fun x => by rw [hf, map_one, map_one, map_one]
            map_mul' := fun a b => key _ _ fun x => by rw [hf, map_mul, map_mul, map_mul, hf, hf]
            map_zero' := key _ _ fun x => by rw [hf, map_zero, map_zero, map_zero]
            map_add' := fun a b => key _ _ fun x => by rw [hf, map_add, map_add, map_add, hf, hf] },
    fun a => by simp [f], fun a => by simp [f], fun x => RingHom.ext fun a => hf x a⟩

structure w574486 (b : w201712 s A) (x : w281707 p A) : Type 1 where
  w482450 : w478571 (b.w560990 x.v711957).core
  B : Type
  [commRing : CommRing B]
  [algebra : Algebra (w274735 p (w080701.w702044 p)) B]
  M : w794575 p (w080701.w702044 p) w482450.K B
  z : B
  w068554 : M.v929462 = w482450.ξ
  w374367 : M.red z = w482450.υ
  w608014 : v088177.w776175 (b.w560990 x.v139867).core M z
  family : w901597 M (v088177.w186083 (b.w560990 x.v139867).core M.coord z)

attribute [instance] w574486.commRing w574486.algebra

variable {b : w201712 s A} {x : w281707 p A}

private theorem w938005 (x : w281707 p A) :
    v088177.w356867 (b.w560990 x.v139867).core = (b.w560990 x.v711957).core :=
  funext fun l => RingHom.congr_fun x.w925993 (b.core l)

theorem w201712.w776169.w305595 (hb : b.w776169) (hp : s.σ.w095456 < p) (x : w281707 p A) :
    Nonempty (w574486 b x) := by
  obtain ⟨C⟩ := (hb.map x.v711957).core.w821605 (w966102 (w080701.w702044 p) hp)
  have hA : v088177.w847755 (v088177.w356867 (b.w560990 x.v139867).core) C.ξ C.υ := by
    rw [w938005]
    exact C.w630916
  obtain ⟨B, _, _, M, z, hbase, w418967, hw⟩ := (hb.map x.v139867).core.w893438 hA
  obtain ⟨F⟩ := hw.w463788
  exact ⟨{ w482450 := C, B := B, M := M, z := z, w068554 := hbase, w374367 := w418967, w608014 := hw, family := F }⟩

namespace w574486

variable (C : w574486 b x)

abbrev w404988 (i : w962455 s.σ.g) : C.w482450.K := (b.w560990 x.v711957).w056143 C.w482450 i

def w309539 (i j : w962455 s.σ.g) (m : ℕ) : w080701.w702044 p := C.family.w342140 (C.w404988 i ^ m * C.w404988 j)

theorem v014250 {i j : w962455 s.σ.g} {m : ℕ} (h : i.1.1 * m + j.1.1 = p + 1) :
    C.w404988 i ^ m * C.w404988 j ∈ w943667 (w080701.w702044 p) C.w482450.ξ (p + 1) := by
  have hm := w961038 (k := w080701.w702044 p) (f := fun _ : Fin m => C.w404988 i)
    (fun _ => (b.w560990 x.v711957).w778985 C.w482450 i) ((b.w560990 x.v711957).w778985 C.w482450 j)
  rwa [Fin.prod_const, h] at hm

omit C in
theorem w151639 : v088177.w356867 (b.w560990 x.v139867).core = (b.w560990 x.v711957).core :=
  w938005 x

omit C in
theorem w199131 : v088177.w356867 (b.w560990 x.v139867).branch = (b.w560990 x.v711957).branch :=
  funext fun l => RingHom.congr_fun x.w925993 (b.branch l)

theorem w462000 (hb : b.w776169) (i : w962455 s.σ.g) (w : v413650 s.σ.g) {m : ℕ}
    (hp : i.1.1 * (m + 1) + 2 ≤ p) (h : i.1.1 * m + w.1 = p + 1) : ∃ a, C.w309539 i ⟨w, a⟩ m ≠ 0 := by
  have hb' := hb.map x.v711957
  have hx := C.w608014.w346957
  have he := (b.w560990 x.v711957).w778985 C.w482450 i
  have hη := hb'.w617933 C.w482450 w
  rw [← C.w068554] at he hη
  exact (C.family.w832497 hx C.w608014.w705138).w871979 hx
    ((b.w560990 x.v711957).w508246 C.w482450) hp h he (hb'.w885518 C.w482450 i) hη

end w574486

end w439130.w250134
