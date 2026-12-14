import P.M00536
import P.M61630

set_option autoImplicit false
noncomputable section
namespace w581521.w882884.w915899
open Matrix w581521.w397618 w581521.w243304 w581521.L
open w933418 (v921748 w940399 Eqv w524132 w277309 v083616 v159054 v261831)
open w581521.v169275
open w234091 (w966720 v080706 w693447 w001372 w302944 w254000 w762015 w490111 w545402 w394899 w700150 w035830 w230366)

section
variable {p n : ℕ} {v : v921748 p} {π : ℂ} {l m o : Type}
open NumberField in
theorem w993119 (K : w559729) (f : FiniteDimensional ℚ K) : v783488 fun p v => ∀ j, ∀ x ∈ K, x ∈ v.V → ∃ k : ℤ, ∃ y ∈ v.V, x = k + p ^ j * y := by
  have : NumberField K := {}
  refine w157990 (w748473 fun i => w946110 (a := algebraMap K ℂ (RingOfIntegers.basis K i)) (Algebra.IsAlgebraic.isAlgebraic _).algebraMap)
    fun p v hp h => ?_
  let A := (integralClosure ℤ ℂ).toSubring ⊓ K.toSubalgebra.toSubring
  have : Algebra.IsIntegral ℤ A := ⟨fun a => (isIntegral_algebraMap_iff (B := ℂ)).1 a.2.1⟩
  have r : ∀ s ∈ K, IsIntegral A s → s ∈ w254209 v := fun s m i => by
    have := congrArg (fun a : 𝓞 K => algebraMap K ℂ (algebraMap _ K a)) ((RingOfIntegers.basis K).sum_repr
      ⟨⟨s, m⟩, (isIntegral_algebraMap_iff (B := ℂ)).1 (isIntegral_trans (A := A) _ i)⟩)
    simp only [map_sum, map_zsmul] at this
    exact (show _ = s from this) ▸ sum_mem fun i _ => zsmul_mem (h i) _
  have k : ∀ x ∈ K, x ∈ v.V → x ∈ w254209 v := fun x m m' => by
    obtain ⟨f, w085608, z⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (Algebra.IsAlgebraic.isAlgebraic (⟨x, m⟩ : K)).algebraMap
    have z' := Polynomial.aeval_primPart_eq_zero w085608 z
    rw [Polynomial.aeval_eq_sum_range] at z'
    obtain ⟨s, c, u, i, j⟩ := v974137.T.v807956 v.V A (fun a h => v974137.T.w090660 h.1 _ (intCast_mem _)) m' _
      (fun i => (f.primPart.coeff i : ℂ)) (fun i => intCast_mem _ _) (by simpa using z') (by_contra fun n =>
        (Nat.prime_iff_prime_int.1 hp).not_unit (f.isPrimitive_primPart p ((Polynomial.C_dvd_iff_dvd_coeff _ _).2 fun i => by_contra fun d =>
          n ⟨i, Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero fun e => d (e ▸ dvd_zero _)), w925854 hp d⟩)))
    have c' : s ∈ K := (Subring.closure_le (t := K.toSubalgebra.toSubring)).2 (Set.insert_subset m fun _ h => h.2) c
    have := mul_mem (w617407 hp (r s c' i) u) (r _ (mul_mem c' m) j)
    rwa [inv_mul_cancel_left₀ fun e => by simp [e] at u] at this
  intro j
  induction j with
  | zero => exact fun x _ m => ⟨0, x, m, by simp⟩
  | succ j ih =>
    intro x m m'
    obtain ⟨a, y, b, e⟩ := k x m m'
    obtain ⟨a', y', b', e'⟩ := ih y (by
      rw [show y = (x - a) / p by rw [e, add_sub_cancel_left, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hp.ne_zero)]]
      exact div_mem (sub_mem m (intCast_mem _ _)) (natCast_mem _ _)) b
    exact ⟨a + p * a', y', b', by rw [e, e']; push_cast; ring⟩
theorem w464323 (hp : p.Prime) {α : w427199 n ℚ} (h : v327689 v.V.toSubring (v083616 α)) : ∃ d : ℕ, 0 < d ∧ d.Coprime p ∧ ∃ A, w277309 A = (d : ℚ) • α := by
  refine ⟨∏ s : _ × _, (α s.1 s.2).den, Finset.prod_pos fun _ _ => Rat.den_pos _, Nat.Coprime.prod_left fun s _ =>
    (hp.coprime_iff_not_dvd.2 fun ⟨c, e⟩ => hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes (α s.1 s.2).reduced ?_ ⟨c, e⟩)).symm, w912447.1 fun i j => ?_⟩
  · refine Int.natCast_dvd.1 (w377413 (v := v) hp (Eq.trans_lt (congrArg _ ?_) (w942729 (mul_mem (natCast_mem _ c) (h s.1 s.2)) v.lt)))
    rw [← mul_assoc, ← Nat.cast_mul, ← e]
    change _ = _ * ((α s.1 s.2 : ℚ) : ℂ)
    exact_mod_cast (Rat.den_mul_eq_num (α s.1 s.2)).symm
  · obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem (fun s : _ × _ => (α s.1 s.2).den) (Finset.mem_univ (i, j))
    rw [e, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num]
    exact_mod_cast Rat.den_intCast ((α i j).num * c)
def w789840 (v : v921748 p) (π : ℂ) (X : Matrix l m ℂ) : Prop := v327689 v.V.toSubring (π⁻¹ • X)
variable {X Y : Matrix l m ℂ}
theorem w789840.add (h : w789840 v π X) (k : w789840 v π Y) : w789840 v π (X + Y) := by rw [w789840, smul_add]; exact v327689.add h k
theorem w789840.v121055 (h : w789840 v π X) (k : w789840 v π Y) : w789840 v π (X - Y) := by rw [w789840, smul_sub]; exact v327689.v121055 h k
theorem w789840.r [Fintype m] {A : Matrix m o ℂ} (h : w789840 v π X) (k : v327689 v.V.toSubring A) : w789840 v π (X * A) := by
  rw [w789840, ← Matrix.smul_mul]; exact v327689.mul h k
theorem w789840.q [Fintype l] {A : Matrix o l ℂ} (h : w789840 v π X) (k : v327689 v.V.toSubring A) : w789840 v π (A * X) := by
  rw [w789840, ← Matrix.mul_smul]; exact v327689.mul k h
theorem w964187 {N : ℕ} {A B : w427199 n ℤ} (h : w217210 N A B) : w789840 v N (v083616 (w277309 A) - v083616 (w277309 B)) := fun i j => by
  obtain ⟨c, e⟩ := h i j
  rw [show ((N : ℂ)⁻¹ • (v083616 (w277309 A) - v083616 (w277309 B))) i j = (N : ℂ)⁻¹ * (N * c) from congrArg ((N : ℂ)⁻¹ * ·)
    (show ((A i j : ℚ) : ℂ) - (B i j : ℚ) = _ by simpa using congrArg (Int.cast : ℤ → ℂ) e)]
  by_cases z : (N : ℂ) = 0 <;> simp [z]
theorem w637284 {x y : ℂ} (h : v.V.valuation x = 1) (k : v.V.valuation y < 1) : v.V.valuation (x + y) = 1 :=
  (v.V.valuation.map_add_eq_of_lt_left (h ▸ k)).trans h
theorem w946142 {x : ℂ} (h : v.V.valuation x = 1) : x ≠ 0 := fun e => by simp [e] at h
end

variable {D : w063846} {𝔱 : w508236 D.n} {p : ℕ} {v : v921748 p} {θ : w427199 D.n ℚ} {a : w295602 D.n ℚ}
theorem w883293 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {g : w427199 D.n R} (h : L.w954675 D.L g) : L.w954675 D.L (g.map f) := fun x => by
  have e : ∀ i, g.map f * w447472 D.L S (Pi.single i 1) = w447472 D.L S (g.map f *ᵥ Pi.single i 1) * g.map f := fun i => by
    have := congrArg f.mapMatrix (h (Pi.single i 1))
    rw [map_mul, map_mul] at this
    refine (congrArg _ ((congrArg _ (funext fun k => ?_)).trans (w600122 f _).symm)).trans
      (this.trans (congrArg (· * g.map f) ((w600122 f _).trans (congrArg _ (funext fun k => ?_)))))
    · simp [Pi.single_apply, apply_ite f]
    · simp
  rw [w945512, w945512, pi_eq_sum_univ' x]
  simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]
theorem w468310 {θ'} (m : D.y₀ ∈ w398963 𝔱) (h : L.w954675 D.L θ) (i : θ * θ' = 1) (f : ∀ a ∈ 𝔱, θ *ᵥ a = a) : D.Hom D θ := ⟨h, fun y b =>
  (isPreconnected_connectedComponentIn.image (w343542 θ *ᵥ ·) (by fun_prop)).subset_connectedComponentIn
    ⟨_, mem_connectedComponentIn D.mem, (w934931 (W := LinearMap.eqLocus (w343542 θ).mulVecLin .id)).2
      (fun a k => (w506176 θ a).trans (congrArg w729349 (f a k))) m⟩
    (Set.forall_mem_image.2 fun _ c => (w883293 (Rat.castHom ℝ) h).w715738 ((w932100 ..).symm.trans ((congrArg _ i).trans w261683))
      (connectedComponentIn_subset _ _ c)) ⟨y, b, rfl⟩⟩
theorem w321856 (A : w427199 D.n ℚ) (x) : v337716 (w729349 (A *ᵥ x)) = v083616 A *ᵥ v337716 (w729349 x) := (congrArg v337716 (w506176 A x)).symm.trans (w124005 A _)
theorem w032096 (x : w295602 D.n ℚ) : v083616 (ad D.L ℚ x) = ad D.L ℂ (v337716 (w729349 x)) := w600122 (Rat.castHom ℂ) x
theorem w156161 {A B : w427199 D.n ℚ} (h : ∀ a ∈ 𝔱, A *ᵥ a = B *ᵥ a) : ∀ x ∈ v015092 𝔱, v083616 A *ᵥ x = v083616 B *ᵥ x :=
  (Submodule.span_le (p := LinearMap.eqLocus (v083616 A).mulVecLin (v083616 B).mulVecLin)).2 (by
    rintro _ ⟨a, m, rfl⟩
    exact (w321856 A a).symm.trans ((congrArg (fun x => v337716 (w729349 x)) (h a m)).trans (w321856 B a)))
theorem w215262 (ρ : w816339 D 𝔱) {B} (i : B * (1 - ad D.L ℚ a) = 1) : L.w954675 D.L (B * (1 + ad D.L ℚ a)) := fun x => ext_iff_mulVec.2 fun y => by
  have i' := mul_eq_one_comm.1 i
  obtain ⟨u, rfl⟩ : ∃ u, x = (1 - ad D.L ℚ a) *ᵥ u := ⟨B *ᵥ x, by rw [mulVec_mulVec, i', one_mulVec]⟩
  obtain ⟨w, rfl⟩ : ∃ u, y = (1 - ad D.L ℚ a) *ᵥ u := ⟨B *ᵥ y, by rw [mulVec_mulVec, i', one_mulVec]⟩
  have c : B * (1 + ad D.L ℚ a) * (1 - ad D.L ℚ a) = 1 + ad D.L ℚ a := by
    linear_combination (norm := noncomm_ring) i * (1 + ad D.L ℚ a)
  have z : ad D.L ℚ a *ᵥ ad D.L ℚ (ad D.L ℚ a *ᵥ u) *ᵥ ad D.L ℚ a *ᵥ w = 0 := funext fun k => by
    have := w509195.w463762 ρ.wt (v337716 (w729349 a)) (v337716 (w729349 u)) (v337716 (w729349 w))
    rw [← w032096, ← w321856, ← w032096, ← w321856, ← w321856, ← w321856] at this
    simpa [v337716, w729349] using congrFun this k
  rw [← mulVec_mulVec _ (ad D.L ℚ _), mulVec_mulVec u, mulVec_mulVec w (B * _), c, ← one_mulVec (ad D.L ℚ _ *ᵥ _), ← congrArg (· *ᵥ _) i,
    ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  refine congrArg _ ?_
  simp only [add_mulVec, sub_mulVec, one_mulVec, w512220, w550753, mulVec_add, mulVec_sub, z]
  simp only [w343292, sub_mulVec, ← mulVec_mulVec, mulVec_sub]
  abel

theorem w966898 (w723876 : w057177) : w139888 := fun D 𝔱 o => by
  classical
  obtain ⟨ρ⟩ := w723876 D 𝔱 o
  obtain ⟨E, E', t, i, w770846, w082116, w038366, dg⟩ := w748516 ρ
  obtain ⟨P, p1, p2⟩ := w234091.proj 𝔱
  obtain ⟨d₀, P', -, d0, w188036, -⟩ := w234091.w106430 P P
  let s := Set.range (fun x : _ × _ => E x.1 x.2) ∪ Set.range (fun x : _ × _ => E' x.1 x.2) ∪ Set.range fun x : _ × _ => ρ.e x.1 x.2
  have w770129 := (v327689.mul (M := Eᵀ) (fun x y => w770846 y x) w310585).mul w770846
  refine w157990 (w531484 (w993119 (.adjoin ℚ s) (IntermediateField.finiteDimensional_adjoin ?_)) (w809396 (w675419 (w675419 (w782594 (d₀ + 2))
    (w675419 (w907868 w770846) (w907868 w082116))) (w675419 (w376479 fun x => w376479 fun y => w344757 (mem_algebraicClosure_iff.2 (ρ.alg x y)))
      (w675419 (w907868 (w614842 P)) (w376479 fun x => w376479 fun y => w344757 (w340002.inv_mem (w770129 x y))))))))
        fun p v hp ⟨ap, ⟨w641148, a, a'⟩, w341183, w835325, w909490⟩ u u' j w w265582 => ?_
  · rintro _ ((⟨x, rfl⟩ | ⟨x, rfl⟩) | ⟨x, rfl⟩)
    exacts [mem_algebraicClosure_iff'.1 (w770846 _ _), mem_algebraicClosure_iff'.1 (w082116 _ _), (ρ.alg _ _).isIntegral]
  have un : ∀ k : ℕ, 0 < k → k < p → v.V.valuation k = 1 := fun k h h' =>
    (Int.cast_natCast (R := ℂ) k) ▸ w925854 hp (mt Int.natCast_dvd_natCast.1 (Nat.not_dvd_of_pos_of_lt h h'))
  have w780697 : v.V.valuation 2 = 1 := un 2 two_pos (by omega)
  have w314287 := pow_pos hp.pos (j + 1)
  have w837908 : ((p ^ (j + 1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 w314287.ne'
  have πs : ∀ {x}, ((p ^ (j + 1) : ℕ) : ℂ)⁻¹ * x ∈ v.V → v.V.valuation x < 1 := fun {x} h => by
    have := w942729 (mul_mem (pow_mem (natCast_mem _ p) j) h) v.lt
    rwa [← mul_assoc, ← pow_succ', ← Nat.cast_pow, mul_inv_cancel_left₀ w837908] at this
  replace ap := ap (j + 1)
  rw [← Nat.cast_pow] at ap
  have fin := w.c _ _ w314287 (pow_dvd_pow p j.le_succ)
  have pj : ∀ {X : w427199 D.n ℂ}, w789840 v (p ^ (j + 1) : ℕ) X → w789840 v (p ^ j : ℕ) X := fun h => by
    have := h.smul (natCast_mem _ p)
    rwa [smul_smul, pow_succ, Nat.cast_mul, _root_.mul_inv_rev, mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 hp.ne_zero)] at this
  generalize p ^ (j + 1) = N at *
  have i' := mul_eq_one_comm.1 i
  have w766643 := fun σ => dg _ _ (ρ.wt σ)
  have w353116 : ∀ x ∈ v015092 𝔱, v083616 P *ᵥ x = x := fun x m => (w156161 (B := 1) (by simpa using p2) x m).trans (by rw [w501138, one_mulVec])
  have w373856 : ∀ s' : Fin ρ.r → ℂ, (∀ σ, s' σ ∈ IntermediateField.adjoin ℚ s ∧ v.V.valuation (s' σ) = 1 ∧ v.V.valuation (s' σ + 1) = 1) →
      ∃ (d : ℕ) (θ : w427199 D.n ℚ) (l : Fin ρ.r → ℂ), d.Coprime p ∧ w940399 D D d θ ∧ (∀ a ∈ 𝔱, θ *ᵥ a = a) ∧
        (∀ k, v083616 θ *ᵥ ρ.e k = l k.1 ^ (1 - (k.2.1 : ℤ)) • ρ.e k) ∧ ∀ σ, (N : ℂ)⁻¹ * (l σ - s' σ) ∈ v.V := fun s' h => by
    let x := ∑ σ, ((s' σ - 1) / (s' σ + 1)) • ρ.e (σ, 1)
    choose b y m e using fun k => ap (∑ σ, _ * ρ.e (σ, 1) k) (sum_mem fun σ _ => mul_mem (div_mem (sub_mem (h σ).1 (one_mem _))
      (add_mem (h σ).1 (one_mem _))) (IntermediateField.subset_adjoin _ _ (.inr ⟨(_, k), rfl⟩))) (sum_mem fun σ _ =>
        mul_mem (mul_mem (sub_mem (w586507 (h σ).2.1.le) (one_mem _)) (w586507 (by simp [(h σ).2.2]))) (w341183 _ _))
    have w085426 := (o.1.2.1 _).1 (p1 (w684624 b))
    obtain ⟨α, z⟩ : ∃ α : Fin ρ.r → ℂ, ∀ k, v083616 (ad D.L ℚ (P *ᵥ w684624 b)) *ᵥ ρ.e k = (α k.1 * (1 - (k.2.1 : ℂ))) • ρ.e k :=
      ⟨fun σ => ρ.e.repr (v337716 (w729349 (P *ᵥ w684624 b))) (σ, 1), fun k => w032096 _ ▸ (w509195.tor ρ.wt fun σ => by
        rw [w605519, ← w032096, w156161 (B := 0) (by simpa using w085426) _ (ρ.tor σ)]; simp).2 k.1 k.2⟩
    have c : ∀ σ, (N : ℂ)⁻¹ * ((s' σ - 1) / (s' σ + 1) - α σ) ∈ v.V := fun σ => by
      have q : v083616 P *ᵥ y = (N : ℂ)⁻¹ • (x - v337716 (w729349 (P *ᵥ w684624 b))) := by
        rw [w321856, ← congrArg (· - _) (w353116 x (sum_mem fun σ _ => Submodule.smul_mem _ _ (ρ.tor σ))), ← mulVec_sub, ← mulVec_smul]
        exact congrArg _ (funext fun k => by simp [x, e, v337716, w729349, w684624, w837908])
      have := v327689.ad (L := D.L) (w835325.v821038 m)
      rw [q, dg (ad D.L ℂ ((N : ℂ)⁻¹ • (x - v337716 (w729349 (P *ᵥ w684624 b))))) (fun k => (N : ℂ)⁻¹ * (((s' k.1 - 1) / (s' k.1 + 1) - α k.1) * (1 - (k.2.1 : ℂ)))) (fun k => by
        simp [w758509, w550753, ← w032096, x, w963047, smul_mulVec, sub_mulVec, sum_mulVec, z, ρ.wt, smul_smul, ← sub_smul, sub_mul]), w833227 i a a'] at this
      simpa using this (t.symm (σ, 0))
    have n : ∀ σ, v.V.valuation (1 - α σ) = 1 ∧ v.V.valuation (1 + α σ) = 1 := fun σ => by
      obtain ⟨-, h1, h2⟩ := h σ
      have := w946142 h2
      exact ⟨Eq.trans (congrArg _ (by field_simp; ring)) (w637284 (x := 2 / (s' σ + 1)) (by simp [h2, w780697]) (πs (c σ))),
        Eq.trans (congrArg _ (by field_simp; ring)) (w637284 (x := 2 * s' σ / (s' σ + 1)) (by simp [h1, h2, w780697])
          ((v.V.valuation.map_neg _).trans_lt (πs (c σ))))⟩
    have dt : ∀ (X : w427199 D.n ℚ) (l : _ → ℂ), (∀ k, v.V.valuation (l k) = 1) → (∀ k, v083616 X *ᵥ ρ.e k = l k • ρ.e k) → X⁻¹ * X = 1 ∧
        v327689 v.V.toSubring (v083616 X) ∧ ∀ k, v083616 X⁻¹ *ᵥ ρ.e k = (l k)⁻¹ • ρ.e k := fun X l h q => by
      have r : X⁻¹ * X = 1 := nonsing_inv_mul X (Ne.isUnit fun z => by
        have := (Rat.castHom ℂ).map_det X
        rw [z, map_zero, show (Rat.castHom ℂ).mapMatrix X = _ from dg _ _ q, det_mul_right_comm, i', one_mul, det_diagonal] at this
        exact Finset.prod_ne_zero_iff.2 (fun k _ => w946142 (h _)) this.symm)
      refine ⟨r, dg _ _ q ▸ (w833227 i a a').2 fun k => w586507 (h _).le, fun k => ?_⟩
      rw [eq_inv_smul_iff₀ (w946142 (h k)), ← mulVec_smul, ← q, mulVec_mulVec, ← w728465, r, w501138, one_mulVec]
    obtain ⟨r, -, r'⟩ := dt (1 - ad D.L ℚ (P *ᵥ w684624 b)) (fun k => 1 - α k.1 * (1 - (k.2.1 : ℂ))) (by
      rintro ⟨σ, k⟩
      fin_cases k <;> norm_num [n]) fun k => by
        rw [show v083616 (1 - _) = v083616 1 - v083616 _ from map_sub (Rat.castHom ℂ).mapMatrix _ _, w501138, sub_mulVec, z, sub_smul, one_mulVec, one_smul]
    have g := w215262 ρ r
    have f : ∀ a ∈ 𝔱, ((1 - ad D.L ℚ (P *ᵥ w684624 b))⁻¹ * (1 + ad D.L ℚ (P *ᵥ w684624 b))) *ᵥ a = a := fun a m => by
      simpa only [← mulVec_mulVec, add_mulVec, sub_mulVec, w085426 a m, add_zero, sub_zero, one_mulVec] using congrArg (· *ᵥ a) r
    have q : ∀ k, v083616 ((1 - ad D.L ℚ (P *ᵥ w684624 b))⁻¹ * (1 + ad D.L ℚ (P *ᵥ w684624 b))) *ᵥ ρ.e k =
        ((1 + α k.1) / (1 - α k.1)) ^ (1 - (k.2.1 : ℤ)) • ρ.e k := fun k => by
      rw [w728465, show v083616 (1 + _) = v083616 1 + v083616 _ from map_add (Rat.castHom ℂ).mapMatrix _ _, w501138, ← mulVec_mulVec, add_mulVec, z,
        one_mulVec, mulVec_add, mulVec_smul, r', smul_smul, ← add_smul]
      refine congrArg (· • _) ?_
      obtain ⟨σ, k⟩ := k
      fin_cases k <;> norm_num <;> ring
    generalize (1 - ad D.L ℚ (P *ᵥ w684624 b))⁻¹ * (1 + ad D.L ℚ (P *ᵥ w684624 b)) = θ at g f q
    obtain ⟨r, m1, r'⟩ := dt θ _ (fun k => by simp [n]) q
    obtain ⟨d, e0, e1, A, e2⟩ := w464323 hp m1
    obtain ⟨d', w586492, g1, A', g2⟩ := w464323 hp (dt _ _ (fun k => by simp [n]) r').2.1
    have r1 := mul_eq_one_comm.1 r
    refine ⟨d * d', θ, fun σ => (1 + α σ) / (1 - α σ), e1.mul_left g1, w991203.2 ⟨mul_pos e0 w586492, r1, w468310 o.1.1.2.2 g r1 f, w468310 o.1.1.2.2 (g.v308409 r1) r fun a m => by
      conv_lhs => rw [← f a m, mulVec_mulVec, r, one_mulVec], ⟨(d' : ℤ) • A, by rw [w693582, e2, smul_smul, mul_comm d]; push_cast; rfl⟩,
        (d : ℤ) • A', by rw [w693582, g2, smul_smul]; push_cast; rfl⟩, f, q, fun σ => ?_⟩
    have := w946142 (h σ).2.2
    have := w946142 (n σ).1
    rw [show _ * (_ - s' σ) = -((N : ℂ)⁻¹ * ((s' σ - 1) / (s' σ + 1) - α σ) * ((s' σ + 1) / (1 - α σ))) by field_simp; ring]
    exact neg_mem (mul_mem (c σ) (w586507 (by simp [n, (h σ).2.2])))
  have fx : ∀ k, v080706 u *ᵥ w234091.w342685 (w684624 (P' *ᵥ Pi.single k 1)) = w234091.w342685 (w684624 (P' *ᵥ Pi.single k 1)) := fun k => (w234091.w880908 w.c).1 (w265582 _ (by
    rw [w234091.w680328, w188036, smul_mulVec]; exact 𝔱.smul_mem _ (p1 _)))
  have w237790 : v083616 P = (d₀ : ℂ)⁻¹ • v083616 (w277309 P') := by
    rw [show w277309 P' = _ from w188036, eq_inv_smul_iff₀ (Nat.cast_ne_zero.2 d0.ne')]; ext; simp
  have w985925 : (d₀ : ℂ)⁻¹ ∈ v.V := w586507 (by simp [un d₀ d0 (by omega)])
  have mU := w446092 (S := v.V.toSubring) (u N)
  have c1 : w789840 v N ((v083616 (w277309 (u N)) - 1) * v083616 P) := by
    have := (w964187 (v := v) (A := u N * P') (B := P') fun x y => by
      simpa [mul_apply, mulVec, dotProduct, Pi.single_apply] using (w234091.w553346 w.c).2 (fx y) N w314287 x).smul w985925
    rwa [smul_comm, w418333, w728465, ← sub_one_mul, ← mul_smul_comm, ← w237790] at this
  have c2 : ∀ σ, w789840 v N (v083616 (w277309 (u N)) * ad D.L ℂ (ρ.e (σ, 1)) - ad D.L ℂ (ρ.e (σ, 1)) * v083616 (w277309 (u N))) := fun σ => by
    rw [← w353116 _ (ρ.tor σ), w237790, pi_eq_sum_univ' (ρ.e _)]
    simp only [w789840, mulVec_sum, mulVec_smul, smul_mulVec, w963047, w758509, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
      ← Finset.sum_sub_distrib, ← smul_sub, Finset.smul_sum, smul_comm (N : ℂ)⁻¹]
    intro x y
    rw [Matrix.sum_apply]
    refine sum_mem fun k _ => (v327689.smul (v327689.smul ?_ w985925) (w341183 _ _)) x y
    have e : w277309 (ad D.L ℤ (P' *ᵥ Pi.single k 1)) = ((1 : ℕ) : ℚ) • ad D.L ℚ (w684624 (P' *ᵥ Pi.single k 1)) :=
      (w600122 (Int.castRingHom ℚ) _).trans (one_smul ℚ _).symm
    have := w964187 (v := v) (w105326 w.c w.c (by rw [← w234091.w418018, w.h, fx]) e e w314287)
    rwa [w418333, w418333, w728465, w728465, e, Nat.cast_one, one_smul, w032096, show v337716 (w729349 (w684624 (P' *ᵥ Pi.single k 1))) = v083616 (w277309 P') *ᵥ Pi.single k 1 from
      funext fun x => by simp [v337716, w729349, w684624]] at this
  have w915672 : w789840 v N ((v083616 (w277309 (u N)))ᵀ * w825663 D.L ℂ * v083616 (w277309 (u N)) - w825663 D.L ℂ) := by
    have := w964187 (v := v) ((w545402 ((w966720.mul (u := fun N => (u N)ᵀ) (fun _ _ a b x y => w.c _ _ a b y x) (.const (w825663 D.L ℤ))).mul w.c)
      (.const (w825663 D.L ℤ))).2 (by rw [w001372, w001372, w302944, show w693447 (w234091.w277309 (w825663 D.L ℤ)) = _ from (w234091.w549512 D.L).symm]; exact w.h.w825663 w.i) N w314287)
    rwa [w418333, w418333, w728465, w728465, w555943 (w825663 D.L ℤ)] at this
  have w435535 : v327689 (IntermediateField.adjoin ℚ s).toSubalgebra.toSubring (E' * v083616 (w277309 (u N)) * E) := (v327689.mul (fun x y =>
    IntermediateField.subset_adjoin _ _ (.inl (.inr ⟨(x, y), rfl⟩))) (w446092 _)).mul fun x y => IntermediateField.subset_adjoin _ _ (.inl (.inl ⟨(x, y), rfl⟩))
  have w938855 := (a'.mul mU).mul a
  obtain ⟨X, w417174⟩ : ∃ X, X = E' * v083616 (w277309 (u N)) * E := ⟨_, rfl⟩
  have w094317 : v083616 (w277309 (u N)) = E * X * E' := by simp only [w417174, ← mul_assoc, i', one_mul]; rw [mul_assoc, i', mul_one]
  rw [← w417174] at w435535 w938855
  have lc : ∀ Y : w427199 D.n ℂ, E' * (E * Y) = Y := fun Y => by rw [← mul_assoc, i, one_mul]
  have x1 : ∀ x y, (t y).2 = 1 → (N : ℂ)⁻¹ * (X - 1) x y ∈ v.V := fun x y h => by
    have q : ∀ z, (v083616 P * E) z y = E z y := fun z => by
      simp only [mul_apply, w038366]
      exact congrFun (w353116 _ (h ▸ ρ.tor (t y).1 : ρ.e ((t y).1, (t y).2) ∈ _)) z
    have := ((c1.q a').r a) x y
    rw [← mul_assoc, mul_assoc _ _ E, Matrix.smul_apply, mul_apply] at this
    simp only [q] at this
    rwa [← mul_apply, mul_sub, sub_mul, ← w417174, mul_one, i] at this
  have w838305 : w789840 v N (X - diagonal fun x => X x x) := fun x y => by
    by_cases n : x = y
    · simp [n]
    by_cases h : (t y).2 = 1
    · simpa [n] using x1 x y h
    have := (((c2 (t y).1).q a').r a) x y
    rw [w766643, w094317] at this
    simp only [mul_sub, sub_mul, mul_assoc, lc, i, mul_one, Matrix.smul_apply, Matrix.sub_apply, mul_diagonal, diagonal_mul, diagonal_apply_ne _ n,
      sub_zero, Function.comp] at this ⊢
    rw [mul_comm _ (X x y), ← mul_sub, ← smul_mul_assoc] at this
    refine w586507 (Eq.trans_le (Eq.symm ((map_mul ..).trans (mul_right_eq_self₀.2 (.inl ?_)))) (w389279 this))
    have n' := t.injective.ne n
    generalize t x = x', t y = y' at *
    obtain ⟨τ, x'⟩ := x'
    obtain ⟨σ, y'⟩ := y'
    by_cases e : σ = τ <;> fin_cases x' <;> fin_cases y' <;> simp [e] at h n' ⊢ <;> norm_num [w780697]
  have vK := (v327689.mul (M := Eᵀ) (fun x y => a y x) w310585).mul a
  have w161593 : v327689 v.V.toSubring (diagonal fun x => X x x) := fun x y => by rw [diagonal_apply]; split_ifs; exacts [w938855 x x, zero_mem _]
  have w862646 := (((w915672.q (A := Eᵀ) fun x y => a y x).r a).v121055 ((w789840.r (X := (X - diagonal fun x => X x x)ᵀ) (fun x y => w838305 y x) vK).r w938855)).v121055
    (w838305.q (w161593.mul vK))
  rw [show Eᵀ * (_ - w825663 D.L ℂ) * E = Xᵀ * (Eᵀ * w825663 D.L ℂ * E) * X - Eᵀ * w825663 D.L ℂ * E by
    rw [mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, ← transpose_mul, w094317]; simp only [mul_assoc, i, mul_one, transpose_mul],
    transpose_sub, diagonal_transpose] at w862646
  have w776711 : ∀ σ, (Eᵀ * w825663 D.L ℂ * E) (t.symm (σ, 0)) (t.symm (σ, 2)) ≠ 0 := fun σ z => by
    refine mt (det_eq_zero_of_row_eq_zero (A := Eᵀ * w825663 D.L ℂ * E) (t.symm (σ, 0))) (by
      simp [det_ne_zero_of_left_inverse i, w084195 D.mem]) (t.symm.surjective.forall.2 fun ⟨τ, k⟩ => ?_)
    have := congrArg (fun Y => (Eᵀ * Y * E) (t.symm (σ, 0)) (t.symm (τ, k))) (w650301 (L := D.L) (ρ.e (σ, 1)))
    simp only [mul_add, add_mul, ← mul_assoc, ← transpose_mul] at this
    rw [w766643, mul_assoc _ E', mul_assoc _ _ E, mul_assoc _ _ E, mul_assoc _ E', i, mul_one, transpose_mul, diagonal_transpose, mul_assoc, ← mul_assoc Eᵀ,
      ← mul_assoc _ E] at this
    generalize Eᵀ * w825663 D.L ℂ * E = K at *
    by_cases e : σ = τ <;> fin_cases k <;> first | simpa [e] using this | simpa [e] using z
  generalize Eᵀ * w825663 D.L ℂ * E = K at *
  rw [show ∀ d : w427199 D.n ℂ, Xᵀ * K * X - K - (Xᵀ - d) * K * X - d * K * (X - d) = d * K * d - K from fun d => by noncomm_ring] at w862646
  obtain ⟨l, el⟩ : ∃ l : _ → ℂ, ∀ k, l k = X (t.symm k) (t.symm k) := ⟨_, fun _ => rfl⟩
  have w023185 : ∀ σ, (N : ℂ)⁻¹ * (l (σ, 0) * l (σ, 2) - 1) ∈ v.V := fun σ => by
    have := w776711 σ
    refine Set.mem_of_eq_of_mem ?_ (mul_mem (w862646 (t.symm (σ, 0)) (t.symm (σ, 2))) (w909490 (t.symm (σ, 0)) (t.symm (σ, 2))))
    simp only [Matrix.smul_apply, Matrix.sub_apply, mul_diagonal, diagonal_mul, ← el, smul_eq_mul]
    field_simp
  have lv : ∀ k, l k ∈ v.V := fun k => el k ▸ w938855 _ _
  have w573261 : ∀ σ, v.V.valuation (l (σ, 0)) = 1 := fun σ => (w389279 (lv _)).eq_of_not_lt fun h =>
    (w942729 (lv (σ, 2)) h).ne (by simpa using w637284 (map_one _) (πs (w023185 σ)))
  choose k w456038 w475049 using fun σ => show ∃ k : ℕ, (0 < k ∧ k < 3) ∧ v.V.valuation (l (σ, 0) / k + 1) = 1 by
    by_cases h : v.V.valuation (l (σ, 0) + 1) < 1
    · exact ⟨2, by omega, Eq.trans (congrArg _ (by push_cast; ring)) (w637284 (x := 2⁻¹) (by simp [w780697]) (w942729 (x := 2⁻¹) (w586507 (by simp [w780697])) h))⟩
    · exact ⟨1, by omega, by simpa using (w389279 (add_mem (lv _) (one_mem _))).eq_of_not_lt h⟩
  have w450018 : ∀ σ, v.V.valuation (k σ) = 1 := fun σ => un _ (w456038 σ).1 (by have := w456038 σ; omega)
  obtain ⟨d, θ, μ, e1, e2, w694113, w033666, w574061⟩ := w373856 (k ·) fun σ => ⟨natCast_mem _ _, w450018 σ, Nat.cast_succ (R := ℂ) _ ▸ un _ (k σ).succ_pos (by have := w456038 σ; omega)⟩
  obtain ⟨d', θ', μ', g1, g2, w731638, w969539, w120277⟩ := w373856 (fun σ => l (σ, 0) / k σ) fun σ => ⟨div_mem (el _ ▸ w435535 _ _) (natCast_mem _ _), by simp [w573261, w450018], w475049 σ⟩
  have m1 : ∀ σ, v.V.valuation (μ' σ) = 1 := fun σ => by simpa using w637284 (x := l (σ, 0) / k σ) (by simp [w573261, w450018]) (πs (w120277 σ))
  have w066881 : ∀ σ, (N : ℂ)⁻¹ * (μ σ * μ' σ - l (σ, 0)) ∈ v.V := fun σ => by
    have := w946142 (w450018 σ)
    convert add_mem (mul_mem (w574061 σ) (w586507 (m1 σ).le)) (mul_mem (w120277 σ) (natCast_mem _ (k σ))) using 1
    field_simp; ring
  have z : w789840 v N (diagonal ((fun k => (μ k.1 * μ' k.1) ^ (1 - (k.2.1 : ℤ))) ∘ t) - diagonal fun x => X x x) := fun x y => by
    by_cases n : x = y
    swap
    · simp [n]
    obtain ⟨⟨σ, k⟩, rfl⟩ := t.symm.surjective y
    have w894543 : v.V.valuation (μ σ * μ' σ) = 1 := by simpa using w637284 (w573261 σ) (πs (w066881 σ))
    have := w946142 w894543
    have w258653 := w066881 σ
    simp only [n, Matrix.smul_apply, Matrix.sub_apply, diagonal_apply_eq, Function.comp, t.apply_symm_apply, ← el, smul_eq_mul]
    generalize μ σ * μ' σ = y at *
    fin_cases k
    · simpa using w258653
    · simpa [← el, ← mul_neg] using neg_mem (x1 (t.symm (σ, 1)) (t.symm (σ, 1)) (by simp))
    · refine Set.mem_of_eq_of_mem ?_ (neg_mem (mul_mem (add_mem (w023185 σ) (mul_mem w258653 (lv (σ, 2)))) (w586507 (x := y⁻¹) (by simp [w894543]))))
      norm_num; field_simp; ring
  have z' := ((z.v121055 w838305).q a).r a'
  rw [sub_sub_sub_cancel_right, mul_sub, sub_mul, ← w094317, ← dg (v083616 (θ * θ')) _ fun k => by
    rw [w728465, ← mulVec_mulVec, w969539, mulVec_smul, w033666, smul_smul, mul_zpow, mul_comm]] at z'
  obtain ⟨c, c0, cp, B, eB⟩ := w464323 (v := v) hp (α := (p ^ j : ℚ)⁻¹ • (θ * θ' - w277309 (u (p ^ j)))) (by
    have := (pj z').v121055 (w964187 fin)
    rw [sub_sub_sub_cancel_right] at this
    exact fun x y => by simpa using this x y)
  refine ⟨d * d' * c, θ * θ', ((d * d' : ℕ) : ℤ) • B, (e1.mul_left g1).mul_left cp, mul_one (θ * θ') ▸ w138600 (w138600 e2 g2) (w089934 c0),
    fun a m => by rw [← mulVec_mulVec, w731638 a m, w694113 a m], ?_⟩
  rw [w693582, eB, smul_smul, smul_smul, smul_smul]
  have : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  congr 1; push_cast; field_simp

end w581521.w882884.w915899
