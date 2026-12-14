import P.M74162
import P.M69575

set_option autoImplicit false
noncomputable section
namespace w872523.P.v514832
open Matrix w595962 w807688

variable {K : w870640} {A : w589644 K} {e : w340002 →+* ℂ} {g : ℕ} (F : w683817 A e g)

theorem v048702 (N : ℕ+) (m m' : v589840 g → ℤ) : F.torsion (fun i => m i / N) = F.torsion (fun i => m' i / N) ↔
    (fun i => (m i : ZMod N)) = fun i => (m' i : ZMod N) := by
  have := F.w151986 1 N m m'
  rwa [one_smul, map_one, Matrix.map_one _ rfl rfl, one_mulVec] at this

def v918804 (N : ℕ+) : (v589840 g → ZMod N) →+ w807688.w207321 A := .mk' (fun p => F.torsion fun i => ((p i).cast : ℤ) / N) fun a b =>
  ((v048702 F N _ fun i => (a i).cast + (b i).cast).2 (funext fun i => by simp)).trans
    ((congrArg F.torsion (funext fun i => by rw [Int.cast_add, add_div]; rfl)).trans (F.torsion.map_add _ _))

theorem w739192 (N : ℕ+) (m : v589840 g → ℤ) : v918804 F N (fun i => m i) = F.torsion fun i => m i / N :=
  (v048702 F N _ m).2 (funext fun i => by simp)

theorem w414949 (N : ℕ+) : Function.Injective (v918804 F N) := fun a b h => by simpa using (v048702 F N _ _).1 h

theorem w268799 (s : w807688.v419327 K) (N : ℕ+) (p : v589840 g → ZMod N) : s • v918804 F N p = v918804 F N ((F.law s).map (· N) *ᵥ p) :=
  (F.w151986 s N _ _).2 (by simp)

theorem w111783 (N : ℕ+) (R : w807688.w207321 A) (o : (N : ℕ) • R = 0) : ∃ p, v918804 F N p = R := by
  have inj : Function.Injective (w300491.map A (i := algebraMap K w340002) e rfl) := v790910.w350878 (w357067.w664428.w321856 A) e rfl
  obtain ⟨z, hz⟩ := F.w930496.surj (w300491.map A e rfl R)
  obtain ⟨m, q⟩ := (F.kernel ((N : ℕ) • z)).1 (by rw [map_nsmul, hz, ← map_nsmul, o, map_zero])
  refine ⟨fun i => m i, inj ?_⟩
  rw [w739192, F.map_torsion, ← hz]
  refine congrArg F.exp (nsmul_right_injective N.ne_zero ?_)
  beta_reduce
  rw [q, ← mulVec_smul]
  exact congrArg _ (funext fun i => by simp [mul_div_cancel₀])

theorem w555095 (s : w807688.v419327 K) (i j : v589840 g) : F.law s i j ∈ w603599 := by
  simp only [w603599, Subring.mem_iInf]
  rintro N N' ⟨c, h⟩
  have c0 : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (h ▸ N'.ne_zero))
  have d : ∀ m : v589840 g → ℤ, F.torsion (fun i => m i / N) = c • F.torsion fun i => m i / N' := fun m => by
    rw [← map_nsmul]
    exact congrArg _ (funext fun i => by rw [Pi.smul_apply, nsmul_eq_mul, h, Nat.cast_mul]; field_simp)
  have u : ∀ n : ℕ+, (fun i => ((Pi.single j 1 : v589840 g → ℤ) i : ZMod n)) = Pi.single j 1 := fun n => funext fun i => by
    simp [Pi.single_apply]
  have a := (F.w151986 s N' (Pi.single j 1) fun i => (F.law s i j N').cast).2 (by rw [u, mulVec_single_one]; exact funext fun i => by simp)
  have b := (F.w151986 s N (Pi.single j 1) fun i => (F.law s i j N').cast).1 (by rw [d, d, smul_comm, a])
  rw [u, mulVec_single_one] at b
  exact ((congrFun b i).trans (ZMod.intCast_cast _)).symm

end w872523.P.v514832

open w872523.P.v514832 CategoryTheory MonObj Multiplicative in
theorem w872523.P.w676138 (_ : w872523.w023956) : w872523.w846000 := by
  intro K _ A _ e
  obtain ⟨F⟩ := ((w595962.w700985 K).2 (w691979 A) e).1
  let h : Multiplicative (w807688.w207321 (w691979 A)) →* w207321 A := .mk' (fun P => P.toAdd.hom) fun _ _ => rfl
  have hi : Function.Injective h := fun _ _ p => p
  let r : v419327 K → Matrix (w810138.w613553 A.v931964) (w810138.w613553 A.v931964) w603599 := fun s => .of fun i j => ⟨F.law (w670872 s) i j, w555095 F _ i j⟩
  have w344810 := Matrix.map_injective (m := w810138.w613553 A.v931964) (n := w810138.w613553 A.v931964) (f := w603599.subtype) Subtype.val_injective
  refine ⟨⟨⟨F.complex, ⟨⟨r, w344810 (F.law.map_one.trans (Matrix.map_one _ rfl rfl).symm)⟩, fun s t =>
    w344810 ((F.law.map_mul (w670872 s) (w670872 t)).trans (Matrix.map_mul (f := w603599.subtype) (L := r s) (M := r t)).symm)⟩⟩,
    fun n => h.comp (AddMonoidHom.toMultiplicative (v918804 F n)), fun n => ⟨hi.comp (w414949 F n), fun P => ⟨?_, fun o => ?_⟩⟩,
    fun s n p => .trans (Over.OverMorphism.ext rfl) (congrArg w807688.w300491.hom (w268799 F (w670872 s) n p))⟩,
    F, rfl, fun _ => rfl, fun n m => congrArg w807688.w300491.hom (w739192 F n m)⟩
  · rintro ⟨p, rfl⟩
    rw [← map_pow, show p ^ (n : ℕ) = 1 from funext fun i => show (n : ℕ) • p.toAdd i = 0 by simp, map_one]
  · obtain ⟨p, q⟩ := w111783 F n (Additive.ofMul P) (hi ((h.map_pow (ofAdd (Additive.ofMul P)) n).trans (o.trans h.map_one.symm)))
    exact ⟨ofAdd p, congrArg w807688.w300491.hom q⟩
