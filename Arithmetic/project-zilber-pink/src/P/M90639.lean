import P.M21202
import P.M42255
import P.M70851

set_option autoImplicit false
noncomputable section
namespace w837530.B
open Matrix w581521 w581521.L w581521.w234091 w581521.w234091.w236753 w175273 w175273.L w175273.w892357
open w810138 (v460876 w300491)
open w228282 (w982834)
variable {g r j : ℕ} {B : w892357 g} {B' : w892357 (g * j)} {e : Fin j × Fin B.D.n ≃ Fin B'.D.n}
  {b : Fin B.w878712.n → v460876 g ℤ} {b' : Fin B'.w878712.n → v460876 (g * j) ℤ}

theorem w968694 {R : Type} : Function.Injective (w399838.U.w283160 (R := R) e) := fun x y h => funext fun i => funext fun k => by
  simpa only [w399838.U.w283160, Equiv.symm_apply_apply] using congrFun h (e (i, k))
theorem w998298 {R : Type} (z : w295602 B'.D.n R) : w399838.U.w283160 e (fun i k => z (e (i, k))) = z := funext fun k =>
  congrArg z (e.apply_symm_apply k)
theorem w196184 {R : Type} {n : ℕ} {B : w892357 n} {z w : w295602 B.E.n R} (h : z ∘ (B.e ∘ .inl) = w ∘ (B.e ∘ .inl))
    (h' : z ∘ (B.e ∘ .inr) = w ∘ (B.e ∘ .inr)) : z = w := funext fun i => by
  obtain ⟨i | i, rfl⟩ := B.e.surjective i
  exacts [congrFun h i, congrFun h' i]
section
variable {R S : Type} [Field R] [CharZero R] [Field S] {x x' : Fin j → w295602 B.E.n R} {z z' : w295602 B'.E.n R}
variable (e b b') in
def w287700 {R : Type} [Field R] (x : Fin j → w295602 B.E.n R) (z : w295602 B'.E.n R) : Prop :=
  v153280 R b' (z ∘ (B'.e ∘ .inl)) = v024928 R j (fun i => v153280 R b (x i ∘ (B.e ∘ .inl))) ∧
    z ∘ (B'.e ∘ .inr) = w399838.U.w283160 e fun i => x i ∘ (B.e ∘ .inr)
omit [CharZero R] in
theorem w323244 {n g : ℕ} (b : Fin n → v460876 g ℤ) (f : R →+ S) (x : w295602 n R) : v153280 S b (f ∘ x) = (v153280 R b x).map f := by
  ext p q
  simp only [w845736, Matrix.sum_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_sum, mul_comm _ (Int.cast _),
    ← zsmul_eq_mul, map_zsmul, Function.comp_apply]
omit [CharZero R] in
theorem w287700.map (h : w287700 e b b' x z) (f : R →+ S) : w287700 e b b' (fun i => f ∘ x i) (f ∘ z) :=
  ⟨(w323244 b' f _).trans ((congrArg (Matrix.map · f) h.1).trans ((w752266 f.map_zero j _).trans
    (congrArg _ (funext fun _ => (w323244 b f _).symm)))), congrArg (f ∘ ·) h.2⟩
variable (m : w558391 B.w878712 b B.π) (m' : w558391 B'.w878712 b' B'.π)
include m' in
theorem w287700.w145165 (h : w287700 e b b' x z) (h' : w287700 e b b' x z') : z = z' := w196184 (m'.w843041 (h.1.trans h'.1.symm)) (h.2.trans h'.2.symm)
include m
theorem w287700.inj (h : w287700 e b b' x z) (h' : w287700 e b b' x' z) : x = x' := funext fun i =>
  w196184 (m.w843041 (congrFun (w398108 j (h.1.symm.trans h'.1)) i)) (congrFun (w968694 (h.2.symm.trans h'.2)) i)
include m'
omit [CharZero R] in
theorem w287700.w059037 (p : w399838.U.w353565 e) (h : w287700 e b b' x z) (h' : w287700 e b b' x' z') :
    w287700 e b b' (fun i => ad B.E.L R (x i) *ᵥ x' i) (ad B'.E.L R z *ᵥ z') := ⟨by
  rw [w578466 B'.w938532, m'.w059037, h.1, h'.1, ← map_mul, ← map_mul, ← map_sub]
  exact congrArg _ (funext fun i => by rw [w578466 B.w938532, m.w059037]; rfl), by
  rw [w075962 B'.w938532, h.2, h'.2, p.1]
  exact congrArg _ (funext fun i => (w075962 B.w938532 _ _ _).symm)⟩
variable (e R) in
theorem w402764 : ∃ t : (Fin j → w295602 B.E.n R) →ₗ[R] w295602 B'.E.n R, ∀ x, w287700 e b b' x (t x) := by
  choose s hs using fun x : Fin j → w295602 B.E.n R => m'.w246833 (w953503 j (fun i => v153280 R b (x i ∘ (B.e ∘ .inl))) fun _ => m.w154094 _)
  obtain ⟨t, h⟩ : ∃ t : _ → w295602 B'.E.n R, ∀ x, w287700 e b b' x (t x) :=
    ⟨fun x => v780494 B'.e (s x) _, fun x => ⟨(congrArg _ (w578995 _ _)).trans (hs x), w349374 _ _⟩⟩
  refine ⟨⟨⟨t, fun x y => (h _).w145165 m' ⟨?_, congrArg₂ (· + ·) (h x).2 (h y).2⟩⟩, fun c x => (h _).w145165 m' ⟨?_, congrArg (c • ·) (h x).2⟩⟩, h⟩
  · rw [Pi.add_comp, map_add, (h x).1, (h y).1, ← map_add]
    exact congrArg _ (funext fun i => (map_add _ _ _).symm)
  · refine (map_smul _ c (t x ∘ _)).trans ?_
    rw [(h x).1, ← map_smul]
    exact congrArg _ (funext fun i => (map_smul (v153280 R b) c (x i ∘ _)).symm)
end
theorem w872357 (a : w481439) (p : w399838.U.w353565 e) : ∃ q t, w156585 (E := B.E) (F := B'.E) q t ∧
    ∀ x : Fin j → B.P r, (∀ i, (x i).1 ∈ w982834 g r) → B'.v687841 (w837530.w283160 e x) = t fun i => B.v687841 (x i) := by
  obtain ⟨b, -, m⟩ := w326895 B.w979631
  obtain ⟨b', -, m'⟩ := w326895 B'.w979631
  obtain ⟨q, hq⟩ := w402764 e ℚ m m'
  obtain ⟨t, ht⟩ := w402764 e ℝ m m'
  refine ⟨q, t, ⟨fun x y h => (ht x).inj m (h ▸ ht y), fun x y => ((hq x).w059037 m m' p (hq y)).w145165 m' (hq _),
    fun x y => ((ht x).w059037 m m' p (ht y)).w145165 m' (ht _), fun φ x => ((ht x).map φ.toAddMonoidHom).w145165 m' (hq _),
    fun x => ((hq x).map (Rat.castHom ℝ).toAddMonoidHom).w145165 m' (ht _)⟩, fun x h => w287700.w145165 m' ⟨?_,
      (w349374 _ _).trans (congrArg (w399838.U.w283160 e) (funext fun i => (w349374 (e := B.e) _ (x i).2).symm))⟩ (ht _)⟩
  have c := w609088 a h
  rw [m'.w040329 (w228282.v918804 _) (w228282.w018871.w419421 j _ h).2, funext fun i => m.w040329 (w228282.v918804 _) (h i).2] at c
  simp only [w775123, w578995]
  exact smul_right_injective _ two_ne_zero (c.trans (map_smul (v024928 ℝ j) (2 : ℝ) fun i => v153280 ℝ b (B.π (w228282.v918804 (x i).1))))
theorem w901569 {α X : Type} [AddGroup X] (f : α → X) (p : Fin j → α) (i : Fin j) (z : α) :
    ((fun k => f (Function.update p i z k)) - fun k => f (p k)) = Pi.single i (f z - f (p i)) := funext fun k => by
  rcases eq_or_ne k i with rfl | h <;> simp [*]

theorem w683382 (a : w481439) (y : w037870) (d : w262357) : w554999 := fun g r j B B' e p => by
  have X : ∀ x : Fin j → B.P r, w837530.w283160 e x ∈ B'.X (r * j) ↔ ∀ i, x i ∈ B.X r := fun x =>
    ⟨fun h i => ⟨w047769 j _ h.1 i, (p.2.1 fun i => (x i).2).1 h.2 i⟩, fun h => ⟨w228282.w018871.w419421 j _ fun i => (h i).1, (p.2.1 _).2 fun i => (h i).2⟩⟩
  obtain ⟨q, t, L, f⟩ := w872357 (r := r) a p
  refine ⟨fun x z h => funext fun i => Prod.ext (congrFun (w050589 j (congrArg Prod.fst h)) i) 
      (congrFun (w968694 (e := e) (a₁ := fun i => (x i).2) (a₂ := fun i => (z i).2) (congrArg Prod.snd h)) i),
    X, ?_, fun l x i o => ?_, fun l x₀ x o w => ?_⟩
  · obtain ⟨𝔨, h⟩ := v807956 (g := g) (r := r) (j := j) a
    refine ⟨(𝔨, ⊤), fun z => ⟨fun o => ?_, ?_⟩⟩
    · obtain ⟨m, T, u⟩ := (h _).1 o.1
      exact ⟨w579889 m o.2.1, fun i => (T i, fun k => z.2 (e (i, k))), Prod.ext u (w998298 _)⟩
    · rintro ⟨m, x, rfl⟩
      exact ⟨(h _).2 ⟨m.1, _, rfl⟩, w105584 m, fun _ _ _ _ => trivial, w889875⟩
  · have m := (X x).1 (w579889 o.1.1 o.2.1)
    obtain ⟨𝔨, n, h⟩ := v892529 a o.1 i
    obtain ⟨k, n', h'⟩ := L.v892529 (f x (fun i => (m i).1) ▸ o.2) (w105584 (m i))
    refine ⟨(𝔨, k), ⟨n, n'⟩, Set.ext fun z => ?_⟩
    have c : ∀ u : ∀ k, Function.update x i z k ∈ B.X r, (w228282.w779923 z.1 - w228282.w779923 (x i).1 ∈ w228282.v015092 𝔨 ↔
        w228282.w779923 (w837530.w283160 e (Function.update x i z)).1 - w228282.w779923 (w837530.w283160 e x).1 ∈ w228282.v015092 l.1) ∧ (B.v687841 z - B.v687841 (x i) ∈ w398963 k ↔
        B'.v687841 (w837530.w283160 e (Function.update x i z)) - B'.v687841 (w837530.w283160 e x) ∈ w398963 l.2) := fun u => ⟨by
      rw [h, ← w901569 (fun z : B.P r => w228282.w779923 z.1), map_sub, ← w815623 a j _ fun i => (u i).1, ← w815623 a j _ fun i => (m i).1]; rfl, by
      rw [h', ← w901569, map_sub, f _ fun i => (u i).1, f _ fun i => (m i).1]⟩
    refine ⟨fun v => ?_, fun v => ?_⟩
    · have u : ∀ k, Function.update x i z k ∈ B.X r :=
        (Function.forall_update_iff x fun _ z => z ∈ B.X r).2 ⟨w579889 v.1.1 v.2.1, fun k _ => m k⟩
      exact ⟨⟨((X _).2 u).1, (c u).1.1 v.1.2⟩, w105584 ((X _).2 u), (c u).2.1 v.2.2⟩
    · have u := (X _).1 (w579889 v.1.1 v.2.1)
      have s := ((Function.forall_update_iff x fun _ z => z ∈ B.X r).1 u).1
      exact ⟨⟨s.1, (c u).1.2 v.1.2⟩, w105584 s, (c u).2.2 v.2.2⟩
  · have s : ∀ r, w228282.w642562.w886607 (⊥ : w228282.Sub r) := fun _ S u => (Submodule.mem_bot ℚ).1 u ▸ isSymm_zero
    have n := fun i => ((((w910872 a y d g r B).2 l x₀).2 o).2.2.1 _ (w i)).1
    have m := fun i => w579889 (n i).1.1 (n i).2.1
    have e1 := up a (T := fun i => (x i).1) (fun i => (n i).1) fun i k => by
      simpa only [sub_sub_sub_cancel_right] using sub_mem (w i).1.2 (w k).1.2
    have v := fun i => ((w997254 a d o).2.1 _ (w i)).2
    have e2 := L.up (fun i => (w997254 a d (n i)).1) (fun i k => by
      simpa only [sub_sub_sub_cancel_right] using sub_mem (v i) (v k)) (f x (fun i => (m i).1) ▸ w105584 ((X x).2 m))
    have w694113 : ∑ i, w228282.w457948 (l.1 ⊓ w228282.v804134 (x i).1 ⊓ o153732 g r) (x i).1 + ∑ i, B.E.w457948 (w384715 l ⊓ B.E.v804134 (B.v687841 (x i))) (B.v687841 (x i)) ≤
        ∑ i, w457948 (l ⊓ w240665 ⊥ (x i)) (x i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [w796677 a (l := l ⊓ w240665 ⊥ (x i)) fun A u => o.1.2.1 A u.1, ← w547785]
      exact add_le_add le_rfl (w525201 a d y (s r) (n i))
    rw [w724533 a d (s _) ((X x).2 m), w547785, f x fun i => (m i).1]
    exact (add_le_add e1 e2).trans (by omega)
end w837530.B
