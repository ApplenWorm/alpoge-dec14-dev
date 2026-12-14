import P.M82696
import P.M47300

set_option autoImplicit false
noncomputable section
namespace w581521.H.w543396
open Matrix Complex w581521.L w581521.w234091.w634216
variable {D : w063846} {y : w295602 D.n ℝ}

theorem w397731 (c : D.w296332 y) (σ : ℂ ≃+* ℂ) (a : ℂ) : Commute ((v665522 D y a).map σ) (D.w046811 y) := by
  have k : Commute (σ.symm.mapMatrix (D.w046811 y)) (D.w046811 y) := by
    have := w343292 (L := D.L) (v337716 y) (σ.symm ∘ v337716 y)
    rw [show ad D.L ℂ (v337716 y) *ᵥ _ = 0 from w174737 c _, w611040] at this
    exact (congrArg (Commute · _) (w600122 σ.symm.toRingHom (v337716 y))).mpr (sub_eq_zero.1 this.symm).symm
  exact (congrArg (Commute _) (σ.mapMatrix.apply_symm_apply _)).mp ((w802578 a k).map σ.mapMatrix).symm
theorem w506182 (w109143 : w810138.F.w781405) (c : D.w296332 y) (K : w870640) [FiniteDimensional ℚ K] [IsGalois ℚ K] (w182341 : I ∈ K) (w983981 : ∀ i, v337716 y i ∈ K) :
    ∃ s : List (ℂ ≃+* ℂ), s.length ≤ Module.finrank ℚ K ∧ (∀ i j, D.v132842 y i j ∈ K ∧ D.pm y i j ∈ K) ∧
      (∀ τ : K ≃ₐ[ℚ] K, ∃! i : Fin s.length, ∀ a : K, s.get i a = τ a) ∧ ∀ a ∈ K, a ≠ 0 → ∃ g, D.v463352 D g ∧ v481252 D g y = y ∧
        g.map Rat.cast = (s.map fun σ : ℂ ≃+* ℂ => (v665522 D y a).map σ).prod := by
  classical
  let ι : w427199 D.n K →+* w427199 D.n ℂ := (algebraMap K ℂ).mapMatrix
  have inj : Function.Injective ι := map_injective (algebraMap K ℂ).injective
  have w942729 : ∀ a ∈ K, ∀ M ∈ ι.range, a • M ∈ ι.range := fun a h _ ⟨M, e⟩ => e ▸ ⟨(⟨a, h⟩ : K) • M, rfl⟩
  have w575353 : D.w046811 y ∈ ι.range := ⟨ad D.L K fun i => ⟨_, w983981 i⟩, w600122 _ _⟩
  have w475049 : (2 : ℂ)⁻¹ ∈ K := inv_mem (ofNat_mem K 2)
  have r1 : D.v132842 y ∈ ι.range := neg_mem (w942729 _ w475049 _ (add_mem (w942729 _ w182341 _ w575353) (pow_mem w575353 2)))
  have r2 : D.pm y ∈ ι.range := w942729 _ w475049 _ (sub_mem (w942729 _ w182341 _ w575353) (pow_mem w575353 2))
  have en : ∀ M ∈ ι.range, ∀ i j, M i j ∈ K := fun _ ⟨M, e⟩ i j => e ▸ (M i j).2
  choose s hs using fun τ : K ≃ₐ[ℚ] K => (w109143 K.toSubfield (Finsupp.Countable.of_moduleFinite (R := ℚ) (M := K))).1
    ((algebraMap K ℂ).comp (τ : K →+* K))
  replace hs : ∀ (τ : K ≃ₐ[ℚ] K) (a : K), s τ a = τ a := hs
  have cm := fun σ a b => w802578 b (w397731 c σ a)
  obtain ⟨l, l1, w079641⟩ : ∃ l : List (K ≃ₐ[ℚ] K), l.Nodup ∧ ∀ τ, τ ∈ l :=
    ⟨Finset.univ.toList, Finset.nodup_toList _, fun τ => Finset.mem_toList.2 (Finset.mem_univ τ)⟩
  refine ⟨l.map s, (List.length_map _).trans_le (l1.length_le_card.trans AlgEquiv.card_le),
    fun i j => ⟨en _ r1 i j, en _ r2 i j⟩, fun τ => ?_, fun a w488808 a0 => ?_⟩
  · obtain ⟨i, p, rfl⟩ := List.getElem_of_mem (w079641 τ)
    refine ⟨⟨i, by simpa using p⟩, fun a => by simp [hs], fun j k => Fin.ext ((l1.getElem_inj_iff (hi := by
      simpa using j.2) (hj := p)).1 (AlgEquiv.ext fun a => Subtype.ext (by simpa [hs] using k a)))⟩
  obtain ⟨m, hm⟩ : v665522 D y a ∈ ι.range := add_mem (add_mem (w942729 _ w488808 _ r1) (w942729 _ (inv_mem w488808) _ r2))
    (sub_mem (sub_mem (one_mem _) r1) r2)
  have e : ∀ τ : K ≃ₐ[ℚ] K, (v665522 D y a).map (s τ) = ι (m.map τ) := fun τ => hm ▸ Matrix.ext fun i j => hs τ _
  have mp : ∀ ρ τ : K ≃ₐ[ℚ] K, (ρ : K →+* K).mapMatrix (m.map τ) = m.map (ρ * τ) := fun _ _ => rfl
  have c2 : ∀ ρ τ : K ≃ₐ[ℚ] K, Commute (m.map ρ) (m.map τ) := fun ρ τ => by
    have := Commute.map (Commute.of_map inj (x := m.map (τ⁻¹ * ρ)) (y := m) (by
      rw [← e, hm]; exact cm _ a a)) (τ : K →+* K).mapMatrix
    rwa [mp, mul_inv_cancel_left] at this
  choose g hg using fun i j => (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ)
    ((l.map fun τ : K ≃ₐ[ℚ] K => m.map τ).prod i j)).2 fun ρ => congrFun (congrFun ((map_list_prod
      (ρ : K →+* K).mapMatrix _).trans (List.Perm.prod_eq' (by
        rw [List.map_map, show _ ∘ _ = (fun τ : K ≃ₐ[ℚ] K => m.map τ) ∘ (ρ * ·) from funext (mp ρ), ← List.map_map]
        exact ((List.perm_ext_iff_of_nodup l1 (l1.map (mul_right_injective ρ))).2 fun τ => iff_of_true (w079641 τ)
          (List.mem_map.2 ⟨ρ⁻¹ * τ, w079641 _, mul_inv_cancel_left _ _⟩)).map _)
        (List.pairwise_map.2 (List.pairwise_of_forall c2))).symm) i) j
  have eg : (of g).map (Rat.cast : ℚ → ℂ) = ((l.map s).map fun σ : ℂ ≃+* ℂ => (v665522 D y a).map σ).prod := by
    rw [List.map_map, show (fun σ : ℂ ≃+* ℂ => (v665522 D y a).map σ) ∘ s = ι ∘ fun τ : K ≃ₐ[ℚ] K => m.map τ from funext e,
      ← List.map_map, ← map_list_prod]
    exact Matrix.ext fun i j => (map_ratCast (algebraMap K ℂ) _).symm.trans (congrArg (algebraMap K ℂ) (hg i j))
  obtain ⟨g1, g2, w731638⟩ : w954675 D.L ((of g).map (Rat.cast : ℚ → ℂ)) ∧ IsUnit ((of g).map (Rat.cast : ℚ → ℂ)) ∧
      (of g).map (Rat.cast : ℚ → ℂ) *ᵥ v337716 y = v337716 y := by
    rw [eg]
    refine List.prod_induction (fun M => w954675 D.L M ∧ IsUnit M ∧ M *ᵥ v337716 y = v337716 y) (fun M M' p q => ⟨p.1.mul q.1,
      p.2.1.mul q.2.1, by rw [← mulVec_mulVec, q.2.2, p.2.2]⟩) ⟨fun x => by rw [one_mul, mul_one, one_mulVec], isUnit_one,
        one_mulVec _⟩ fun M k => ?_
    obtain ⟨σ, -, rfl⟩ := List.mem_map.1 k
    obtain ⟨h1, h2⟩ := w205603 c.1 a0
    have z : v665522 D y a *ᵥ (σ.symm ∘ v337716 y) = σ.symm ∘ v337716 y := by
      rw [w208144 a (s := 0) (by rw [v926915, smul_mulVec, show ad D.L ℂ (v337716 y) *ᵥ _ = 0 from w174737 c _, smul_zero, zero_smul])]
      simp [v157470]
    refine ⟨w883293 σ.symm.toRingHom ((congrArg _ (σ.mapMatrix.symm_apply_apply _)).mpr h1),
      (IsUnit.of_mul_eq_one _ h2).map σ.mapMatrix, funext fun i => ?_⟩
    have := σ.toRingHom.map_mulVec (v665522 D y a) (σ.symm ∘ v337716 y) i
    rw [z, show σ.toRingHom ∘ σ.symm ∘ v337716 y = v337716 y from funext fun j => σ.apply_symm_apply _] at this
    exact this.symm.trans (σ.apply_symm_apply _)
  have fx : w343542 (of g) *ᵥ y = y := funext fun i => ofReal_injective (congrFun ((w801708 _ y).trans ((congrArg (· *ᵥ v337716 y)
    (Matrix.ext fun i j => ofReal_ratCast _)).trans w731638)) i)
  exact ⟨of g, w366866 c.1 g1 g2 fx, fx, eg⟩

end w581521.H.w543396

namespace w581521.w624951.w562731
open Matrix Complex Polynomial w581521.L w581521.H w581521.H.w543396
open w581521.N.w334136 (w224615 w769672 w043612 w592270)
open w399838 (A w524132)
variable {n d e R j T Z : ℕ} {D : w063846} {y : w295602 D.n ℝ} {K : w870640} {a : ℂ} {f : ℤ[X]}

theorem v180813 {a b : ℕ} (z : 2 ≤ Z) (p : a ≤ Z ^ d) (q : b ≤ Z ^ e) : a + b ≤ Z ^ (d + e + 1) := by
  have := p.trans (Nat.pow_le_pow_right (by omega) (d.le_add_right e))
  have := q.trans (Nat.pow_le_pow_right (by omega) (e.le_add_left d))
  have := Nat.mul_le_mul_left (Z ^ (d + e)) z
  rw [pow_succ]
  omega
theorem v504839 {a b : ℕ} (p : a ≤ Z ^ d) (q : b ≤ Z ^ e) : a * b ≤ Z ^ (d + e) := (Nat.mul_le_mul p q).trans_eq (pow_add ..).symm
theorem w794211 (z : 2 ≤ Z) (k : ℕ) : k ≤ Z ^ k := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left z k)
theorem w717619 {x : ℤ} (d : f.natDegree ≤ T) (c : ∀ i, |f.coeff i| ≤ T) (z : 2 ≤ Z) (h : x.natAbs ≤ Z ^ e) :
    (f.eval x).natAbs ≤ Z ^ ((T + 1) * T + e * T) := by
  have h' : |x| ≤ (Z : ℤ) ^ e := by rw [← Int.natCast_natAbs]; exact_mod_cast h
  have : |f.eval x| ≤ ((T + 1) * T : ℕ) * ((Z : ℤ) ^ e) ^ T := by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le d)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (T * ((Z : ℤ) ^ e) ^ T) fun i m => ?_).trans_eq
      (by simp [mul_assoc]))
    rw [abs_mul, abs_pow]
    exact mul_le_mul (c i) ((pow_le_pow_left₀ (abs_nonneg _) h' i).trans (pow_le_pow_right₀ (one_le_pow₀ (by omega))
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 m)))) (by positivity) (by positivity)
  refine le_trans ?_ (v504839 (w794211 z _) (pow_mul Z e T).ge)
  rw [← Int.natCast_natAbs] at this
  exact_mod_cast this
theorem w905812 {x : ℤ} (d : f.natDegree ≤ T) (c : ∀ i, |f.coeff i| ≤ T) (z : 2 ≤ Z) (h : x.natAbs ≤ Z ^ e) (h0 : f.eval x ≠ 0) :
    ∃ a : ℤ, T ≤ a.natAbs ∧ a.natAbs ≤ Z ^ (e + ((T + 1) * T + e * T + (T + e + 1)) + 1) ∧ f.eval x ∣ f.eval a := by
  have u := Nat.le_mul_of_pos_left (T + x.natAbs) (Int.natAbs_pos.2 h0)
  have v := v180813 z h (v504839 (w717619 d c z h) (v180813 z (w794211 z T) h))
  have w : f.eval x ∣ ((f.eval x).natAbs * (T + x.natAbs) : ℕ) := Int.dvd_natCast.2 (dvd_mul_right _ _)
  generalize (f.eval x).natAbs * (T + x.natAbs) = p at u v w
  exact ⟨x + p, by omega, le_trans (by omega) v, by
    simpa using ((w.trans (dvd_of_eq (add_sub_cancel_left x p).symm)).trans (sub_dvd_eval_sub (x + p) x f)).add (dvd_refl _)⟩
theorem v182749 (w774495 : w524132 R) (m : f.Monic) (d : f.natDegree ≤ A 1 R) (r : ∀ z : ℂ, aeval z f = 0 → w399838.w123946 (A 1 R) z) (i : ℕ) :
    |f.coeff i| ≤ A 4 R := by
  have b := coeff_bdd_of_roots_le (B := A 1 R + 1) (Int.castRingHom ℂ) m (IsAlgClosed.splits _) d
    (fun z k => (w399838.K.v783589.w085240 _ z (r z ((eval_map_algebraMap f z).symm.trans (isRoot_of_mem_roots k)))).1) i
  rw [coeff_map, eq_intCast, Complex.norm_intCast, max_eq_left (le_add_of_nonneg_left (Nat.cast_nonneg _))] at b
  have : (A 1 R + 1) ^ A 1 R * (A 1 R).choose (A 1 R / 2) ≤ A 4 R := w399838.w693945.v665522 w774495 (w399838.w693945.w857491 w774495 (w399838.w693945.ad w774495 le_rfl
    (w399838.w693945.w220534 w774495 (by decide))) (w399838.w693945.w743159 (by decide))) ((Nat.choose_le_two_pow _ _).trans
      (w399838.w693945.w857491 w774495 (w399838.w693945.w220534 w774495 (by decide)) (w399838.w693945.w743159 (by decide))))
  exact_mod_cast b.trans (show _ ≤ (A 4 R : ℝ) by exact_mod_cast this)
theorem w563144 (w774495 : w524132 R) : w399838.w123946 R I := ⟨X ^ 2 + C 1, (monic_X_pow_add_C 1 two_ne_zero).ne_zero,
  natDegree_X_pow_add_C.trans_le (le_trans (by decide) w774495), fun i => by
    have : 65536 ≤ R := w774495
    rw [coeff_add, coeff_X_pow, coeff_C, abs_le]
    split_ifs <;> omega, by simp⟩

theorem w273287 (K : w870640) [IsGalois ℚ K] (σ : ℂ ≃+* ℂ) : ∃ τ : K ≃ₐ[ℚ] K, ∀ a : K, σ a = τ a :=
  ⟨σ.toRingHom.toRatAlgHom.restrictNormal' K, fun a => (σ.toRingHom.toRatAlgHom.restrictNormal_commutes K a).symm⟩
theorem w683547 [IsGalois ℚ K] (σ : ℂ ≃+* ℂ) (h : w224615 K d a) : w224615 K d (σ a) :=
  ⟨(w273287 K σ).elim fun τ e => (congrArg (· ∈ K) (e ⟨a, h.1⟩)).mpr (τ _).2, (congrArg (IsIntegral ℤ) ((map_mul σ _ _).trans
    (by rw [map_natCast]))).mp (h.2.1.map σ.toRingHom.toIntAlgHom), fun τ => h.2.2 (σ.trans τ)⟩
theorem w617064 (d0 : 0 < d) (i j : Fin n) : w224615 K d ((1 : w427199 n ℂ) i j) := by
  rw [one_apply]
  split
  exacts [w043612 d0, w592270]
theorem w035946 (L : List (w427199 n ℂ)) (h : ∀ M ∈ L, ∀ i j, w224615 K d (M i j)) (i j : Fin n) :
    w224615 K ((d * (n + 1)) ^ L.length) (L.prod i j) := by
  induction L generalizing i with
  | nil => exact w617064 one_pos i j
  | cons M L ih =>
    rw [List.prod_cons, List.length_cons, pow_succ', mul_right_comm, mul_apply]
    exact w769672 (fun k _ => (h M List.mem_cons_self i k).mul (ih (fun M m => h M (List.mem_cons_of_mem _ m)) k)) (by simp)
theorem w198065 (b : w224615 K d a) (b' : w224615 K d a⁻¹) (p : ∀ i j, w224615 K e (D.v132842 y i j) ∧ w224615 K e (D.pm y i j)) (d0 : 0 < d) (e0 : 0 < e)
    (i j : Fin D.n) : w224615 K (d * 2 * e * 2 * 2) (v665522 D y a i j) := by
  refine (congrArg _ ?_).mp ((((b.add (w043612 d0).v480196 le_rfl).mul (p i j).1).add
    ((b'.add (w043612 d0).v480196 le_rfl).mul (p i j).2) le_rfl).add (w617064 (by positivity) i j) le_rfl)
  simp only [v665522, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  ring
theorem w038871 {x : ℚ} (d0 : 0 < d) (h : w224615 K d x) : x.den ∣ d ∧ ∀ {R j}, w524132 R → d ≤ A j R → w399838.w123946 (A (j + 2) R) x := by
  obtain ⟨w, e : (w : ℚ) = _⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((isIntegral_algebraMap_iff (R := ℤ) (A := ℚ) (B := ℂ)
    (x := d * x)).1 (by simpa using h.2.1))
  have e' : x = w / (d : ℤ) := by rw [e, Int.cast_natCast, mul_div_cancel_left₀ _ (by positivity)]
  refine ⟨Int.natCast_dvd_natCast.1 (by rw [e', ← Rat.divInt_eq_div]; exact Rat.den_dvd _ _), fun w774495 l => ?_⟩
  have b : |x| ≤ d := by exact_mod_cast (norm_ratCast x).ge.trans (h.2.2 (.refl ℂ))
  have c : |w| ≤ (d * d : ℕ) := by
    have : |(w : ℚ)| ≤ d * d := by rw [e, abs_mul, Nat.abs_cast]; gcongr
    exact_mod_cast this
  refine w399838.K.P.w661304 (Rat.castHom ℂ) ?_
  rw [e', map_div₀, map_intCast, map_intCast]
  exact w399838.w624951.w653472 w774495 (w399838.w060607.w511838 (c.trans (Int.ofNat_le.2 (w399838.w693945.v665522 w774495 l l))) (w399838.w693945.w220534 w774495 (by decide)))
    (w399838.w060607.w511838 ((Nat.abs_cast d).trans_le (Int.ofNat_le.2 (w399838.w693945.up l (Nat.le_succ _)))) (w399838.w693945.w220534 w774495 (by decide)))

def w205455 (D : w063846) (y : w295602 D.n ℝ) (v : w295602 D.n ℂ) : Prop := ∃ s : ℂ, (s = 0 ∨ s = 1 ∨ s = -1) ∧ v926915 D.L (v337716 y) *ᵥ v = s • v
theorem w258560 (a : ℂ) : v157470 a 0 = 1 ∧ v157470 a 1 = a⁻¹ ∧ v157470 a (-1) = a := by norm_num [v157470]
theorem w953181 [IsGalois ℚ K] {v : w295602 D.n ℂ} (d0 : 0 < d) (b : w224615 K d a) (b' : w224615 K d a⁻¹) (p : ∀ σ : ℂ ≃+* ℂ, w205455 D y (σ ∘ v))
    (L : List (ℂ ≃+* ℂ)) : ∃ l, w224615 K (d ^ L.length) l ∧ (L.map fun σ : ℂ ≃+* ℂ => (v665522 D y a).map σ).prod *ᵥ v = l • v := by
  induction L with
  | nil => exact ⟨1, w043612 one_pos, (one_mulVec v).trans (one_smul _ v).symm⟩
  | cons σ L ih =>
    obtain ⟨l, h, e⟩ := ih
    obtain ⟨s, m, k⟩ := p σ.symm
    refine ⟨l * σ (v157470 a s), h.mul (w683547 σ ?_), ?_⟩
    · rcases m with rfl | rfl | rfl
      exacts [(congrArg _ (w258560 a).1).mpr (w043612 d0), (congrArg _ (w258560 a).2.1).mpr b', (congrArg _ (w258560 a).2.2).mpr b]
    rw [List.map_cons, List.prod_cons, ← mulVec_mulVec, e, mulVec_smul, mul_smul]
    refine congrArg _ (funext fun i => ?_)
    have := σ.toRingHom.map_mulVec (v665522 D y a) (σ.symm ∘ v) i
    rw [w208144 a k, show σ.toRingHom ∘ σ.symm ∘ v = v from funext fun j => σ.apply_symm_apply _] at this
    exact this.symm.trans ((map_mul σ _ _).trans (congrArg _ (σ.apply_symm_apply _)))
theorem w161593 {O : ValuationSubring ℂ} {H H' M : w427199 n ℂ} (h1 : H ∈ v152324 _ O.toSubring) (h2 : H' ∈ v152324 _ O.toSubring) (i : H * H' = 1)
    {v : w295602 n ℂ} {κ μ : ℂ} (v0 : v ≠ 0) (w269957 : κ ≠ 0) (a : M *ᵥ v = κ • v) (b : (H * M) *ᵥ v = μ • v) :
    O.valuation μ = O.valuation κ := by
  have : Nonempty (Fin n) := (Function.ne_iff.1 v0).nonempty
  obtain ⟨j, hj⟩ := Finite.exists_max fun j => O.valuation (v j)
  have w271445 : 0 < O.valuation (v j) := (Function.ne_iff.1 v0).elim fun i e => (O.valuation.pos_iff.2 e).trans_le (hj i)
  have k : ∀ M ∈ v152324 _ O.toSubring, O.valuation ((M *ᵥ v) j) ≤ O.valuation (v j) := fun M m => by
    rw [mulVec, dotProduct]
    exact O.valuation.map_sum_le fun i _ => (map_mul _ _ _).trans_le ((mul_le_of_le_one_left'
      ((O.valuation_le_one_iff _).2 (w867539.1 m j i))).trans (hj i))
  have e1 : H *ᵥ v = (κ⁻¹ * μ) • v := by rw [mul_smul, ← b, ← mulVec_mulVec, a, mulVec_smul, inv_smul_smul₀ w269957]
  have e2 : v = (κ⁻¹ * μ) • H' *ᵥ v := by rw [← mulVec_smul, ← e1, mulVec_mulVec, mul_eq_one_comm.1 i, one_mulVec]
  have w456038 := k H h1
  rw [e1, Pi.smul_apply, smul_eq_mul, map_mul, mul_le_iff_le_one_left w271445] at w456038
  rw [← mul_inv_cancel_left₀ w269957 μ, map_mul, w456038.antisymm ((le_mul_iff_one_le_left w271445).1
    (((congrArg O.valuation (congrFun e2 j)).trans (map_mul _ _ _)).trans_le (mul_le_mul_right (k H' h2) _))), mul_one]
theorem v451400 (h : y ∈ D.X) {O : ValuationSubring ℂ} {G H H' : w427199 D.n ℂ} (h1 : H ∈ v152324 _ O.toSubring) (h2 : H' ∈ v152324 _ O.toSubring)
    (i : H * H' = 1) (e : G = H * v665522 D y a) (cm : Commute G (D.w046811 y)) (a0 : a ≠ 0) (p1 : O.valuation a < 1) {v : w295602 D.n ℂ} {μ : ℂ}
    (b : G *ᵥ v = μ • v) : w205455 D y v := by
  have c : _ * _ * _ = _ := w906345 (connectedComponentIn_subset _ _ h)
  have k : ∀ s κ w, v157470 a s = κ → κ ≠ 0 → v926915 D.L (v337716 y) *ᵥ w = s • w → G *ᵥ w = μ • w → w = 0 ∨ O.valuation μ = O.valuation κ :=
    fun s κ w u z p q => or_iff_not_imp_left.2 fun w579066 => w161593 h1 h2 i w579066 z (u ▸ w208144 a p) (e ▸ q)
  have g : ∀ w, G *ᵥ w = μ • w → G *ᵥ v926915 D.L (v337716 y) *ᵥ w = μ • v926915 D.L (v337716 y) *ᵥ w := fun w q => by
    rw [mulVec_mulVec, (show Commute G (v926915 D.L (v337716 y)) from cm.smul_right I).eq, ← mulVec_mulVec, q, mulVec_smul]
  unfold w205455
  generalize v926915 D.L (v337716 y) = T at c k g ⊢
  have h' : T *ᵥ T *ᵥ T *ᵥ v = T *ᵥ v := by rw [mulVec_mulVec, mulVec_mulVec, c]
  have e0 := k 0 _ (v - T *ᵥ T *ᵥ v) (w258560 a).1 one_ne_zero (by rw [mulVec_sub, h', sub_self, zero_smul])
    (by rw [mulVec_sub, b, g _ (g _ b), smul_sub])
  have e1 := k 1 _ (T *ᵥ T *ᵥ v + T *ᵥ v) (w258560 a).2.1 (inv_ne_zero a0) (by rw [mulVec_add, h', one_smul, add_comm])
    (by rw [mulVec_add, g _ (g _ b), g _ b, smul_add])
  have e2 := k (-1) _ (T *ᵥ T *ᵥ v - T *ᵥ v) (w258560 a).2.2 a0 (by rw [mulVec_sub, h', neg_one_smul, neg_sub])
    (by rw [mulVec_sub, g _ (g _ b), g _ b, smul_sub])
  rw [map_one] at e0
  rw [map_inv₀] at e1
  have lt := (one_lt_inv₀ (O.valuation.pos_iff.2 a0)).2 p1
  rcases e0 with e0 | e0
  · rcases e1 with e1 | e1
    · exact ⟨-1, .inr (.inr rfl), by linear_combination (norm := module) e1 + e0⟩
    · replace e2 := e2.resolve_right fun e2 => (p1.trans lt).ne (e2.symm.trans e1)
      exact ⟨1, .inr (.inl rfl), by linear_combination (norm := module) (-1 : ℂ) • e0 + (-1 : ℂ) • e2⟩
  · replace e1 := e1.resolve_right fun e1 => lt.ne (e0.symm.trans e1)
    replace e2 := e2.resolve_right fun e2 => p1.ne (e2.symm.trans e0)
    exact ⟨0, .inl rfl, by linear_combination (norm := module) (2⁻¹ : ℂ) • e1 + (-2⁻¹ : ℂ) • e2⟩

end w581521.w624951.w562731
