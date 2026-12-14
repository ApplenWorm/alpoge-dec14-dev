import P.M97374

set_option autoImplicit false
noncomputable section
namespace w872523.P.w446150
open w630365 CategoryTheory MonObj Matrix

variable {α : Type} [Fintype α] [DecidableEq α]

def w391106 (v : GL α ℤ) (a : Matrix α α ℤ) : Matrix α α ℤ := v.1 * a * v⁻¹.1

theorem w261230 (v : GL α ℤ) (a : Matrix α α ℤ) : v⁻¹.1 * w391106 v a * v.1 = a := by
  simp only [w391106, Matrix.mul_assoc, Units.inv_mul, Units.inv_mul_cancel_left, Matrix.mul_one]

theorem w098206 (v : GL α ℤ) (a : Matrix α α ℤ) : w391106 v (v⁻¹.1 * a * v.1) = a := by
  simp only [w391106, Matrix.mul_assoc, Units.mul_inv, Units.mul_inv_cancel_left, Matrix.mul_one]

theorem w283938 (v : GL α ℤ) (a b : Matrix α α ℤ) : w391106 v (a * b) = w391106 v a * w391106 v b := by
  simp only [w391106, Matrix.mul_assoc, Units.inv_mul_cancel_left]

theorem w532794 (v : GL α ℤ) (a b : Matrix α α ℤ) : w391106 v (a + b) = w391106 v a + w391106 v b := by
  simp only [w391106, Matrix.mul_add, Matrix.add_mul]

theorem v493246 {a b : Matrix α α ℤ} (h : ∀ n : ℕ+, ∀ p : α → ZMod n, v930430 (ZMod n) a *ᵥ p = v930430 (ZMod n) b *ᵥ p) :
    a = b := by
  ext x y
  let n : ℕ+ := ⟨(b x y - a x y).natAbs + 1, Nat.succ_pos _⟩
  have h2 := congrFun (h n (Pi.single y 1)) x
  simp only [mulVec_single_one, v930430, col_apply, map_apply] at h2
  have h3 := (ZMod.intCast_eq_intCast_iff_dvd_sub (a x y) (b x y) (n : ℕ)).1 h2
  have h4 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h3 (by
    rw [Int.natAbs_natCast]; exact Nat.lt_succ_self _)
  omega

variable {F : Type} [Field F] {i : F →+* v864631} {G : w969949 F} {t : w229600 α (w703009 i G)}

theorem v584265 (ht : w763072 t) {f : G ⟶ G} {a b : Matrix α α ℤ} (ha : w892880 t t f a) (hb : w892880 t t f b) :
    a = b :=
  v493246 fun n p => Multiplicative.ofAdd.injective ((ht n).1 ((ha n p).symm.trans (hb n p)))

theorem comp {f f' : G ⟶ G} {a b : Matrix α α ℤ} (ha : w892880 t t f a) (hb : w892880 t t f' b) :
    w892880 t t (f ≫ f') (b * a) := by
  intro n p
  have e : (f ≫ f').hom.hom = f.hom.hom ≫ f'.hom.hom := rfl
  rw [e, ← Category.assoc, ha n p, hb n, w099627, ← mulVec_mulVec]

theorem add {f f' f'' : G ⟶ G} {a b : Matrix α α ℤ} (ha : w892880 t t f a) (hb : w892880 t t f' b)
    (h : f''.hom.hom = f.hom.hom * f'.hom.hom) : w892880 t t f'' (a + b) := by
  intro n p
  rw [h, MonObj.comp_mul, ha n p, hb n p, ← map_mul (t n), w170420, add_mulVec, ofAdd_add]

end w872523.P.w446150

open w872523.P.w446150 in
theorem w872523.P.w578772 : w872523.w707379 := by
  intro F α _ _ _ i G t U v O ht D hO
  have w536100 : ∀ a : O, ∃ f, w892880 t t f (w391106 v a) := fun a => D.mor _ ((hO a).1 a.2)
  let φ : O → (G ⟶ G) := fun a => (w536100 a).choose
  have hφ : ∀ a : O, w892880 t t (φ a) (w391106 v a) := fun a => (w536100 a).choose_spec
  have inj : Function.Injective φ := by
    intro a b h
    have h1 : w391106 v a = w391106 v b := v584265 ht (hφ a) (by rw [h]; exact hφ b)
    apply Subtype.ext
    rw [← w261230 v a, h1, w261230]
  have surj : Function.Surjective φ := by
    intro f
    obtain ⟨a, ha, hf, -⟩ := D.mat f
    have hm : v⁻¹.1 * a * v.1 ∈ O := (hO _).2 (by
      show w391106 v (v⁻¹.1 * a * v.1) ∈ U
      rw [w098206]; exact ha)
    refine ⟨⟨v⁻¹.1 * a * v.1, hm⟩, ?_⟩
    have h2 := hφ ⟨v⁻¹.1 * a * v.1, hm⟩
    rw [show w391106 v ((⟨v⁻¹.1 * a * v.1, hm⟩ : O) : Matrix α α ℤ) = a from w098206 v a] at h2
    exact D.ext _ _ a h2 hf
  let e := Equiv.ofBijective φ ⟨inj, surj⟩
  have he : ∀ x, e x = φ x := fun _ => rfl
  refine ⟨e, fun a b => ⟨?_, ?_⟩⟩
  · rw [he, he, he]
    apply D.ext _ _ (w391106 v ((a * b : O) : Matrix α α ℤ)) (hφ _)
    rw [Subring.coe_mul, w283938]
    exact comp (hφ b) (hφ a)
  · rw [he, he, he]
    obtain ⟨f'', hf''⟩ := D.add (φ a) (φ b)
    have h5 : φ (a + b) = f'' := D.ext _ _ _ (hφ (a + b)) (by
      rw [Subring.coe_add, w532794]; exact add (hφ a) (hφ b) hf'')
    rw [h5, hf'']
