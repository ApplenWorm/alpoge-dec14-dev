import P.M94434
import P.M77963
import P.M69756
import P.M84186
import P.M26085

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace w399838.w463310
open Matrix MvPolynomial w581521 w581521.w063846 v999912 Filter Topology K

open Finsupp in
theorem w861244 {σ : Type} {b c R : ℕ} {ζ : ℂ}
    (q : ∀ z : ℂ, w123946 b z → ∃ q : Polynomial ℚ, q.natDegree ≤ c ∧ (∀ i, w123946 c (q.coeff i)) ∧ Polynomial.aeval ζ q = z)
    (l : c + b ≤ R) (l' : c.factorial * c ≤ R) {G : MvPolynomial σ ℂ} (h : v071449 b G) : w417379 ![ζ] R ((c.factorial : ℂ) • G) := by
  choose Q w087246 w105579 w358612 using fun m => q _ (h.2 m)
  choose w w247127 w187560 using fun t : (σ →₀ ℕ) × ℕ => w558391.w029846 v783589.w085240 (w105579 t.1 t.2)
  refine ⟨∑ t ∈ G.support ×ˢ Finset.range (c + 1), monomial (Finsupp.single (.inl 0) t.2 + mapDomain .inr t.1) (w t),
    w558391.w268115 (fun t t' e => ?_) (fun t u => ?_) fun t => (w247127 t).trans (Nat.cast_le.2 l'), ?_⟩
  · have n : ∀ m : σ →₀ ℕ, mapDomain Sum.inr m (.inl (0 : Fin 1)) = 0 := fun m => mapDomain_notin_range _ _ (by simp)
    have e2 : t.2 = t'.2 := by simpa [n] using DFunLike.congr_fun e (.inl 0)
    simp only [e2, add_right_inj] at e
    exact Prod.ext (mapDomain_injective Sum.inr_injective e) e2
  · rw [sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), sum_single_index rfl, sum_mapDomain_index_inj Sum.inr_injective]
    exact (add_le_add (Finset.mem_range_succ_iff.1 (Finset.mem_product.1 u).2)
      ((le_totalDegree (Finset.mem_product.1 u).1).trans h.1)).trans l
  rw [map_sum, Finset.sum_product]
  refine ((congrArg _ G.as_sum).trans Finset.smul_sum).trans (Finset.sum_congr rfl fun m _ => ?_)
  rw [smul_monomial, ← w358612 m, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le (w087246 m)), Finset.smul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [aeval_monomial, prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _), prod_single_index (by exact pow_zero _),
    prod_mapDomain_index_inj Sum.inr_injective, eq_intCast, ← map_intCast (C : ℂ →+* MvPolynomial σ ℂ), w187560, monomial_eq,
    smul_eq_mul, Rat.smul_def, ← mul_assoc, C_mul, C_pow, mul_assoc]
  rfl
theorem w897141 : w428408 := fun R B => by
  obtain ⟨-, -, ζ, z, -, -, q, -⟩ := v783589.w397363 R {z | w123946 R z} B fun _ h => h
  have k := fun r (P : MvPolynomial (Fin r) ℂ) => w861244 (G := P) q (w693945.ad B le_rfl (w693945.v381367 le_rfl)) (R := A 2 R) (by
    obtain ⟨c, e⟩ := Nat.exists_eq_add_of_le' (w693945.w220534 (j := 1) B (by decide : 2 ≤ 65536))
    refine le_trans ?_ (w693945.w857491 B le_rfl le_rfl)
    rw [e, pow_succ]
    refine Nat.mul_le_mul_right _ ?_
    clear e
    induction c with
    | zero => decide
    | succ c h => rw [Nat.factorial_succ, pow_succ']; exact Nat.mul_le_mul_left _ (h.trans (Nat.pow_le_pow_left (by omega) _)))
  refine ⟨ζ, _, z, Nat.factorial_pos _, w693945.w249014 B le_rfl, k, fun r S d p m p' e => d () p () p' (fun P Q u v => ?_) m⟩
  have f := fun {P} => w558391.w807417 (K := ℂ) (P := P) (f := (Prod.fst : Fin r × Unit → _)) (le_trans (by decide) B) Prod.fst_injective
  have := e _ (w338266 (w614314 (k r _ (f u)) (k r _ (f v))) (w693945.ad B le_rfl le_rfl))
  simp only [map_sub, smul_eval, eval_rename, sub_eq_zero, mul_right_inj' (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _) : (_ : ℂ) ≠ 0)] at this
  exact this

theorem w273828 (F S) : w895796 F S := fun g nm D M R sd l b lb y ⟨cm, ay⟩ => by
  replace sd := w276988.w899648 sd lb
  replace l : v080436 M b := ⟨l.1, l.2.1, l.2.2.trans lb⟩
  have z : w343542 (0 : w427199 D.n ℚ) = 0 := Matrix.map_zero _ Rat.cast_zero
  have d := nm.w779923 D D 0 y M M b sd sd l l (fun _ _ => w558391.w923847 (n := 0) (l.1.trans_le l.2.2) zero_le_one Int.cast_zero.symm) ay
    ⟨fun x => by simp, ⟨by rw [z, Matrix.mul_zero], cm.2⟩, fun x _ => by rw [z, zero_mulVec, zero_add]; exact cm.1⟩
  simp only [z, zero_mulVec, zero_add] at d
  have r := (nm.nm D M b sd l).r
  have B : w524132 (F b) := sd.1.trans (J.v124077 g b)
  have n := ((S.C D).base M l.1 l.2.1).1.model.ne y cm.1
  obtain ⟨i, i0⟩ := Function.ne_iff.1 n
  generalize (S.C D).θ M = θ at *
  have := v783589.w303121.w975141 B
  have : w219439 (w975141 B) ((S.C D).r M) 0 := ⟨r⟩
  have := (w673381.v376620 (s := w975141 B) d).comp
  have e : w671894 (A 9 (F b)) fun x : V _ => x i = 1 ∧ ∃ a, w547025 D.X θ (fun _ => θ y) (a, x) := w946645 (w975141 B) 9
  refine ⟨n, _, inv_ne_zero i0, fun j => w060607.w758391 (((w276988.w356777 (w693945.w641148 B) (o097893 (w975141 B) _ 9) e (x := (θ y i)⁻¹ • θ y)
    ⟨inv_mul_cancel₀ i0, _, y, cm.1, 1, _, one_ne_zero, inv_ne_zero i0, rfl⟩).2 ((Set.countable_singleton ((θ y i)⁻¹ • θ y)).mono ?_)).1 (j, ()))
    (w693945.w400815.trans_le (w693945.w620359 g (by decide)))⟩
  rintro _ ⟨u, _, _, -, _, t, -, -, ⟨⟩⟩
  exact congrArg (· • θ y) (eq_inv_of_mul_eq_one_left u)

variable {D : w063846} {M k r : ℕ} {θ : w295602 D.n ℝ → V r}
theorem w686557 (lv : w581521.F.w249175) (h : w240050.w053045 M k θ) : v568754.w654877 D M θ k := ⟨h.2.1, fun j f => ⟨h.2.2.2.2 j f, fun ⟨P, p, e⟩ =>
  ⟨((h.1.choose_spec.1.full.choose_spec.2 j f).2 ⟨P, p, e⟩).1, fun γ a y u => by
    rw [e _ ((((lv D M).1 γ).1 a).1.2.le ⟨y, u, rfl⟩), e y u, pow_mul, ← w228282.w145791 p]
    exact congrArg (eval · P) (_root_.funext fun i => (h.2.2.1 i).2 γ a y u)⟩⟩⟩
theorem w193957 (c : v783488.w122178 D) {f y} (m : D.w750543 f) (u : y ∈ D.X) (p) :
    W.v592540 D (c.B.col p) f y = fderiv ℂ (fun v => f (c.pt v)) (c.cd y) (Pi.single p 1) := by
  obtain ⟨a, -, e⟩ := c.bij.2 y u
  have i : Set.InjOn (D.co D.y₀) D.X := fun x v x' v' q => (c.bij.2 x v).2.1.symm.trans ((congrArg c.pt (c.op.2.2.2.1
    ((c.bij.2 x v).2.2.trans (q.trans (c.bij.2 x' v').2.2.symm)))).trans (c.bij.2 x' v').2.1)
  rw [← (((w964983.P.w733708 c).1 m).differentiableAt (c.op.1.mem_nhds a)).lineDeriv_eq_fderiv]
  refine EventuallyEq.deriv_eq (((show Tendsto (fun s : ℂ => c.cd y + s • (Pi.single p 1 : Fin c.N → ℂ)) (𝓝 0) (𝓝 (c.cd y)) from
    Continuous.tendsto' (by fun_prop) _ _ (by simp)).eventually (c.op.1.mem_nhds a)).mono fun s v => congrArg f ?_)
  obtain ⟨x, w⟩ := c.bij.1 _ v
  rw [← i.leftInvOn_invFunOn x, ← (c.bij.2 _ x).2.2, w, mulVec_add, mulVec_smul, mulVec_single_one, e]
theorem w557394 (lv : w581521.F.w249175) (wz : w234091.w023450) (F S) : w771932 F S := fun g nm wo w626589 va D M R sd l c k w456038 bs => by
  have b := ((S.C D).base M l.1 l.2.1).1
  have e : c.N = W.v426578 D := (wz D M _ _ _ l.1 l.2.1 b c _ w964983.P.w350410).1.trans w581521.w569026.w725121.w424742
  have r := J.v124077 g
  have h := fun β => wo D R (w626589 D R sd).1 (w626589 D R sd).2 (F (F R)) ((r _).trans (r _)) M k _ _ β ⟨l.1, l.2.1, l.2.2.trans ((r _).trans (r _))⟩
    ((w693945.ad (j := 8) (sd.1.trans (r R)) (w693945.v381367 (w456038.trans (r R))) (w693945.v381367 (nm.nm D M R sd l).r)).trans (g.le _)) ⟨bs.2.2.2.1, w686557 lv bs⟩
    fun x u => va D M R sd l x (((r _).trans (r _)).trans u)
  have p := fun i y u => w193957 c (y := y) (b.w499379 i).1 u
  obtain ⟨N, B, Ω, pt, cd, op, h1, h2, h3, h4⟩ := c
  obtain rfl : N = W.v426578 D := e
  obtain ⟨t, P, t0, q⟩ := h B.col ⟨mulVec_injective_iff.1 op.2.2.2.1, fun i => congrArg (·.col i) op.2.2.2.2⟩
  refine ⟨t, P, t0, fun I => ⟨(q I).1, fun m => w060607.w758391 ((q I).2.1 m) ?_, fun y u => Eq.trans (congrArg (fun A => det A ^ k)
    (congrArg of (_root_.funext fun j => congrArg _ (_root_.funext fun i => (p (I j) y u i).symm)))) ((q I).2.2 y u)⟩⟩
  exact ((J.w308532 g).mono (J.w844177 g (a := 2) (b := 99) (by decide) R)).trans (J.w844177 (J.w308532 g) (a := 2) (b := 99) (by decide) R)

end w399838.w463310
