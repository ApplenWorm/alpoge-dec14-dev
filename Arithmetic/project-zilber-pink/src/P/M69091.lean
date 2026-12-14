import P.M84176
import P.M29412
import P.M79770

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace w581521.w248003.w971503
open Matrix w581521.L w581521.LT w581521.LT.A.K w581521.w209888.R w581521.w608183
open Algebra (adjoin commute_of_mem_adjoin_self)
open w209888 (w579530 v657442)
variable {n : ℕ} {L : w148367 n} {e : w427199 n ℂ} {S T : w579530 n ℂ} {s t : w295602 n ℂ} (R : w288919 L T)

theorem w325698 {κ : Type} {M N : Matrix κ (Fin n) ℂ} (a : ∀ t ∈ T, M *ᵥ t = N *ᵥ t) (b : ∀ i, M *ᵥ R.z i = N *ᵥ R.z i) : M = N := by
  refine ext_iff_mulVec.2 fun y => ?_
  rw [← sub_add_cancel y (∑ i, R.π i *ᵥ y), mulVec_add, mulVec_add, a _ (R.dec y).1, mulVec_sum, mulVec_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => (w259038 R i y).elim fun c k => by rw [k, mulVec_smul, mulVec_smul, b])
theorem w983442 (f : Fin R.m → ℂ) : (∀ t ∈ T, (∑ i, f i • R.π i) *ᵥ t = 0) ∧ ∀ j, (∑ i, f i • R.π i) *ᵥ R.z j = f j • R.z j := by
  exact ⟨fun t m => by simp [sum_mulVec, smul_mulVec, w308164 R _ m], fun j => by simp [sum_mulVec, smul_mulVec, w550011]⟩
theorem w306911 (p : s ∈ T) (q : t ∈ T) : v027078 L s t = ∑ i, R.α i s * R.α i t := by
  have k : ∀ i, (R.π i).trace = 1 := fun i => by
    choose φ h using fun j => w259038 R i (Pi.single j 1)
    have e : ∀ a j, R.π i a j = φ j * R.z i a := fun a j => by simpa using congrFun (h j) a
    obtain ⟨a, z : _ ≠ (0 : ℂ)⟩ := Function.ne_iff.1 (w449191 R i)
    refine mul_right_cancel₀ z (.trans ?_ ((congrFun (R.w314679 i).2.1 a).trans (one_mul _).symm))
    simp only [trace, diag_apply, mulVec, dotProduct, e, Finset.sum_mul, mul_right_comm]
  rw [v027078, w891079, w325698 R (M := ad L ℂ s * ad L ℂ t) (N := ∑ i, (R.α i s * R.α i t) • R.π i) (fun y m => by
    rw [← mulVec_mulVec, (R.w648953 t q).1 y m, mulVec_zero, (w983442 R _).1 y m]) fun j => by
    rw [← mulVec_mulVec, ((R.w648953 t q).2 j).1, mulVec_smul, ((R.w648953 s p).2 j).1, smul_smul, mul_comm,
      (w983442 R fun i => R.α i s * R.α i t).2]]
  simp [trace_sum, k]
theorem w206267 : R.m ≤ n := by
  have : LinearIndependent ℂ R.z := Fintype.linearIndependent_iff.2 fun g h i => by
    simpa [mulVec_sum, mulVec_smul, w550011, w449191 R i] using congrArg (R.π i *ᵥ ·) h
  simpa using this.fintype_card_le_finrank
theorem w996693 (p : s ∈ T) (ψ : ℂ → ℂ) (h : ψ 0 = 0) (k : ∀ μ, ψ μ * ψ μ = ψ μ) : ∑ i, ψ (R.α i s) • R.π i ∈ adjoin ℂ {ad L ℂ s} ∧
    (∑ i, ψ (R.α i s) • R.π i) * ∑ i, ψ (R.α i s) • R.π i = ∑ i, ψ (R.α i s) • R.π i := by
  obtain ⟨M, m, a⟩ := w732004 (ad L ℂ s) ψ
  obtain ⟨b, c⟩ := w983442 R fun i => ψ (R.α i s)
  exact ⟨Set.mem_of_eq_of_mem (w325698 R (fun t q => by rw [b t q, a 0 t (((R.w648953 s p).1 t q).trans (zero_smul ℂ t).symm), h, zero_smul])
    fun j => (c j).trans (a _ _ ((R.w648953 s p).2 j).1).symm) m, w325698 R (fun t q => by rw [← mulVec_mulVec, b t q, mulVec_zero])
      fun j => by rw [← mulVec_mulVec, c, mulVec_smul, c, smul_smul, k]⟩

section
variable {v : Val ℂ} {ι κ μ : Type}
theorem w174531 (k : ℤ) : v.ν k ≤ 1 := by
  exact intCast_mem (⟨⟨⟨⟨{x | v.ν x ≤ 1}, fun a b => (map_mul v.ν _ _).trans_le (mul_le_one₀ a (v.ν.nonneg _) b)⟩, v.ν.map_one.le⟩,
    fun a b => (v.w173738 _ _).trans (max_le a b), v.ν.map_zero.trans_le zero_le_one⟩, fun a => (v.ν.map_neg _).trans_le a⟩ : Subring ℂ) k
theorem w652651 {A : Matrix ι κ ℂ} (a : w779333 v 1 A) (k : ℤ) : w779333 v 1 ((k : ℂ) • A) := by
  exact fun i j => (map_mul v.ν _ _).trans_le (mul_le_one₀ (w174531 k) (v.ν.nonneg _) (a i j))
theorem v858588 [Fintype κ] {A : Matrix ι κ ℂ} {B : Matrix κ μ ℂ} (a : w779333 v 1 A) (b : w779333 v 1 B) : w779333 v 1 (A * B) := by
  exact one_mul (1 : ℝ) ▸ a.mul b zero_le_one zero_le_one
theorem w255345 {d : ℕ} {i : Fin R.m} (h : w617460 v d (adjoin ℂ {ad L ℂ (R.c i)})) (l : Fin n) :
    v.ν (d * v027078 L (R.c i) (Pi.single l 1)) ≤ 1 := by
  classical
  have p := w939428 R i
  have e : ad L ℂ (R.c i) = ∑ k ∈ (Finset.univ.image (R.A i)).erase 0, (k : ℂ) •
      ∑ j, (if R.α j (R.c i) = k then 1 else 0 : ℂ) • R.π j := w325698 R (fun t q => by
    rw [sum_mulVec]
    simp only [(R.w648953 _ p).1 t q, smul_mulVec, (w983442 R _).1 t q, smul_zero, Finset.sum_const_zero])
    fun j => by
      rw [sum_mulVec]
      simp only [((R.w648953 _ p).2 j).1, smul_mulVec, (w983442 R _).2, w045045, Int.cast_inj]
      by_cases z : R.A i j = 0 <;> simp [z]
  rw [v027078, w891079, ← smul_eq_mul, ← trace_smul, ← smul_mul_assoc]
  refine v660036 _ zero_le_one fun a _ => v858588 (fun a b => ?_) (fun a b => ?_) a a
  · rw [e, Finset.smul_sum, Matrix.sum_apply]
    refine v660036 _ zero_le_one fun k m => ?_
    obtain ⟨x, y⟩ := w996693 R p (fun μ => if μ = k then 1 else 0) (if_neg (Int.cast_ne_zero.2 (Finset.ne_of_mem_erase m)).symm)
      fun μ => by split_ifs <;> simp
    rw [smul_comm]
    exact w652651 (h _ x y) k a b
  · rw [show ad L ℂ (Pi.single l 1) a b = (L.c l a b : ℤ) by simp [ad, Pi.single_apply]]
    exact w174531 _

variable (σ : w496833 L S) (w855738 : w071842 L e S) (z : ∀ b, (∀ t ∈ S ⊓ T, ad L ℂ t *ᵥ b = 0) → b ∈ S ⊔ w915899 L S)
include σ w855738
theorem w382967 (m : s ∈ w915899 L S) : e *ᵥ s = 0 := by
  exact σ.v253188 fun y => (w855738.2.1 s y).trans (σ.w443008 s (w459168.1 m) _ (w855738.le y))
theorem v926915 : ∀ a, e *ᵥ a = a → ad L ℂ a * e = e * ad L ℂ a := by
  exact fun a h => w855738.w067924 σ (σ.sub a (w855738.v509008.2 h))
include z R
theorem v266335 : ∀ t ∈ T, ad L ℂ t * e = e * ad L ℂ t := by
  intro t m
  obtain ⟨y, p, c, q, rfl⟩ := Submodule.mem_sup.1 (z t fun u k => (R.w648953 u k.2).1 t m)
  exact w855738.w067924 σ fun w k => by rw [w512220, add_mulVec, w820623 (w459168.1 q w k), add_zero]; exact σ.sub y p w k
theorem w687699 : ∃ s ∈ S ⊓ T, ∃ ρ ∈ adjoin ℂ {ad L ℂ s}, ρ * ρ = ρ ∧ (∀ t ∈ T, ρ *ᵥ t = 0) ∧ ∀ j, ρ *ᵥ R.z j = e *ᵥ R.z j := by
  classical
  have c : ∀ i, e *ᵥ R.z i = R.z i → R.c i ∈ S ⊓ T := fun i h => ⟨w855738.v509008.2 (w930729 R w855738.1 (v926915 σ w855738) (v266335 R σ w855738 z) h), w939428 R i⟩
  obtain ⟨s, m, h⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists (S ⊓ T)
    (fun p : {i // e *ᵥ R.z i = R.z i} × Option {j // e *ᵥ R.z j = 0} => R.α p.1 - p.2.elim 0 fun j => R.α j) (by
      rintro ⟨⟨i, h⟩, _ | ⟨j, k⟩⟩
      · exact ⟨_, c i h, by simp [w445955]⟩
      by_contra q
      replace q : ∀ t ∈ S ⊓ T, R.α i t = R.α j t := fun t m => by_contra fun u => q ⟨t, m, sub_ne_zero.2 u⟩
      have f := w407094 R w855738.1 (v926915 σ w855738) (v266335 R σ w855738 z) h
      obtain ⟨y, p, w, o, u⟩ := Submodule.mem_sup.1 (z (ad L ℂ (R.z (R.w571971 i)) *ᵥ R.z j) fun t m => by
        rw [v511422, ((R.w648953 t m.2).2 _).1, ((R.w648953 t m.2).2 _).1, ((R.w648953 t m.2).2 _).2, q t m, w758509, smul_mulVec, mulVec_smul,
          neg_smul, neg_add_cancel])
      have := congrArg (e *ᵥ ·) u
      simp only [mulVec_add, w382967 σ w855738 o, w855738.v509008.1 p, ← w948028 (v926915 σ w855738 _ f), k, mulVec_zero, add_zero] at this
      rw [this, zero_add] at u
      refine w986444 (w180977 R i).1 (w180977 R i).2.1 (w449191 R j) 2 (by rw [((R.w648953 _ (w939428 R i)).2 j).1, ← q _ (c i h), w445955])
        (w664542 σ (u ▸ o) fun x r => by rw [v027078, w519622, w459168.1 r _ (w855738.v509008.2 f), mulVec_zero, dotProduct_zero, neg_zero]) fun l => ?_
      norm_cast
      positivity)
  obtain ⟨x, y⟩ := w996693 R m.2 (fun μ => if ∃ i, e *ᵥ R.z i = R.z i ∧ R.α i s = μ then 1 else 0)
    (if_neg fun ⟨i, p, q⟩ => h (⟨i, p⟩, none) ((sub_zero _).trans q)) fun μ => by split_ifs <;> simp
  refine ⟨s, m, _, x, y, (w983442 R _).1, fun j => ((w983442 R _).2 j).trans ?_⟩
  obtain k | k := w258246 R w855738.1 (v266335 R σ w855738 z) j
  · rw [if_pos ⟨j, k, rfl⟩, one_smul, k]
  · rw [if_neg fun ⟨i, p, q⟩ => h (⟨i, p⟩, some ⟨j, k⟩) (sub_eq_zero.2 q), zero_smul, k]
theorem v233583 (m : s ∈ S ⊓ T) (h : ∀ i, e *ᵥ R.z i = R.z i → v027078 L (R.c i) s = 0) : s = 0 := by
  have k : ∀ i, ∀ t ∈ T, v027078 L (R.c i) t = R.α i t * v027078 L (R.z (R.w571971 i)) (R.z i) := fun i t p => by
    rw [v027078, w288919.c, w519622, w605519, ((R.w648953 t p).2 i).1, mulVec_neg, dotProduct_neg, neg_neg, mulVec_smul, dotProduct_smul, smul_eq_mul]
  have : ad L ℂ s * e = 0 := w325698 R (fun t p => by
    rw [← mulVec_mulVec, (R.w648953 s m.2).1 _ (w327595 R (v266335 R σ w855738 z) p), zero_mulVec]) fun i => by
      rw [← mulVec_mulVec, zero_mulVec]
      obtain q | q := w258246 R w855738.1 (v266335 R σ w855738 z) i
      · rw [q, ((R.w648953 s m.2).2 i).1, (mul_eq_zero.1 ((k i s m.2).symm.trans (h i q))).resolve_right fun u => ?_, zero_smul]
        have := (w306911 R (w939428 R i) (w939428 R i)).symm.trans (k i _ (w939428 R i))
        simp only [u, mul_zero, w045045] at this
        norm_cast at this
        simpa [w346566] using (Finset.sum_mul_self_eq_zero_iff _ _).1 this i (Finset.mem_univ i)
      · rw [q, mulVec_zero]
  exact σ.w258507 m.1 (σ.w443008 s fun a p => w820623 (by rw [← w855738.v509008.1 p, mulVec_mulVec, this, zero_mulVec]))
theorem w569646 {d : ℕ} (h : ∀ t ∈ S ⊓ T, w617460 v d (adjoin ℂ {ad L ℂ t})) :
    w779333 v 1 ((((n.factorial * (n * (n * n) + 1) ^ n).factorial * (w825663 L ℤ).det.natAbs * d ^ 2 : ℕ) : ℂ) • e) := by
  classical
  obtain ⟨s, m, ρ, r1, r2, w080042, w773159⟩ := w687699 R σ w855738 z
  obtain ⟨κ, a, a1, a2, a3⟩ := exists_linearIndependent' ℂ fun i : {i // e *ᵥ R.z i = R.z i} => R.c i
  have := Fintype.ofInjective a a1
  have cs : ∀ p, R.c (a p) ∈ S ⊓ T := fun p => ⟨w855738.v509008.2 (w930729 R w855738.1 (v926915 σ w855738) (v266335 R σ w855738 z) (a p).2), w939428 R _⟩
  obtain ⟨G, g⟩ : ∃ G : Matrix κ κ ℤ, ∀ p q, G p q = ∑ j, R.A (a p) j * R.A (a q) j := ⟨of _, fun _ _ => rfl⟩
  obtain ⟨H, h1, h2⟩ : ∃ H : Matrix κ (Fin n) ℂ, (∀ u, Hᵀ *ᵥ u = ∑ p, u p • R.c (a p)) ∧
      ∀ x p, ((H * w825663 L ℂ) *ᵥ x) p = v027078 L (R.c (a p)) x := ⟨of fun p => R.c (a p), fun u => funext fun l => by
    simp [mulVec, dotProduct, mul_comm], fun x p => congrFun (mulVec_mulVec x _ _).symm p⟩
  have h3 : ∀ u, (H * w825663 L ℂ) *ᵥ Hᵀ *ᵥ u = (Int.castRingHom ℂ).mapMatrix G *ᵥ u := fun u => funext fun p => by
    simp only [h2, h1, v027078, mulVec_sum, mulVec_smul, dotProduct_sum, dotProduct_smul, w306911 R (cs _).2 (cs _).2, w045045]
    simp [mulVec, dotProduct, g, mul_comm]
  have h4 : ∀ u, Hᵀ *ᵥ u ∈ S ⊓ T := fun u => h1 u ▸ sum_mem fun p _ => Submodule.smul_mem _ _ (cs p)
  have k : ∀ w ∈ S ⊓ T, (H * w825663 L ℂ) *ᵥ w = 0 → w = 0 := fun w p q => v233583 R σ w855738 z p fun i o =>
    (Submodule.span_le (p := LinearMap.ker ((w496529 L).flip w))).2 (Set.range_subset_iff.2 fun l => (h2 w l).symm.trans (congrFun q l))
      (a2.ge (Submodule.subset_span ⟨⟨i, o⟩, rfl⟩))
  have w586492 : G.det ≠ 0 := fun q => by
    obtain ⟨u, u0, u1⟩ := exists_mulVec_eq_zero_iff.2 (((Int.castRingHom ℂ).map_det G).symm.trans (by rw [q, map_zero]))
    exact u0 (funext (Fintype.linearIndependent_iff.1 a3 u ((h1 u).symm.trans (k _ (h4 u) ((h3 u).trans u1)))))
  have id : (G.det : ℂ) • e = (G.det : ℂ) • ρ + Hᵀ * ((Int.castRingHom ℂ).mapMatrix G.adjugate * (H * w825663 L ℂ)) := w325698 R (fun t p => by
    rw [add_mulVec, smul_mulVec, smul_mulVec, w080042 t p, smul_zero, zero_add, ← mulVec_mulVec, ← sub_eq_zero]
    refine k _ (sub_mem (Submodule.smul_mem _ _ ⟨w855738.le t, w327595 R (v266335 R σ w855738 z) p⟩) (h4 _)) ?_
    rw [mulVec_sub, h3, mulVec_mulVec, ← Matrix.mul_assoc, ← map_mul, mul_adjugate, map_zsmul, map_one, ← Int.cast_smul_eq_zsmul ℂ,
      Matrix.smul_mul, Matrix.one_mul, smul_mulVec, mulVec_smul, sub_eq_zero]
    exact congrArg _ (funext fun q => by rw [h2, h2, ← w855738.2.1, w855738.v509008.1 (cs q).1])) fun j => by
      rw [add_mulVec, smul_mulVec, smul_mulVec, w773159, ← mulVec_mulVec, ← mulVec_mulVec, show (H * w825663 L ℂ) *ᵥ R.z j = 0 from
        funext fun q => (h2 _ q).trans (mul_left_cancel₀ two_ne_zero (by
          rw [← w445955 R j, ← smul_eq_mul, v027078, ← dotProduct_smul, ← mulVec_smul, ← ((R.w648953 _ (w939428 R j)).2 j).1, ← neg_inj,
            ← w519622, (R.w648953 _ (w939428 R j)).1 _ (cs q).2]
          simp)), mulVec_zero, mulVec_zero, add_zero]
  have y : w779333 v 1 ((d : ℂ) • (H * w825663 L ℂ)) := fun p l => by
    simpa [← h2] using w255345 R (h _ (cs p)) l
  obtain ⟨q, hq⟩ : G.det * (w825663 L ℤ).det ∣ ((n.factorial * (n * (n * n) + 1) ^ n).factorial * (w825663 L ℤ).det.natAbs : ℕ) := by
    rw [Nat.cast_mul]
    refine mul_dvd_mul (Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 w586492) ?_)))
      (Int.dvd_natAbs.2 dvd_rfl)
    have c : Fintype.card κ ≤ n := a3.fintype_card_le_finrank.trans_eq (Module.finrank_fin_fun ℂ)
    have := det_le (A := G) (abv := AbsoluteValue.abs) (x := (n * (n * n) + 1 : ℕ)) fun p q => by
      rw [g]
      refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ (n * n : ℤ) fun j _ => (abs_mul _ _).trans_le
        (mul_le_mul ((R.co _).2.2 j).2 ((R.co _).2.2 j).2 (abs_nonneg _) n.cast_nonneg))).trans ?_
      rw [Finset.card_fin, nsmul_eq_mul]
      exact_mod_cast (Nat.mul_le_mul_right _ (w206267 R)).trans (Nat.le_succ _)
    rw [AbsoluteValue.abs_apply, ← Int.natCast_natAbs, nsmul_eq_mul] at this
    exact le_trans (by exact_mod_cast this) (Nat.mul_le_mul (Nat.factorial_le c) (Nat.pow_le_pow_right (Nat.succ_pos _) c))
  have u : (Int.castRingHom ℂ).mapMatrix (w825663 L ℤ).adjugate * (H * w825663 L ℂ)ᵀ = ((w825663 L ℤ).det : ℂ) • Hᵀ := by
    rw [transpose_mul, show (w825663 L ℂ)ᵀ = (Int.castRingHom ℂ).mapMatrix (w825663 L ℤ) from w307637 fun a b => by
      rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec, w198395]; rfl, ← Matrix.mul_assoc, ← map_mul, adjugate_mul,
      map_zsmul, map_one, ← Int.cast_smul_eq_zsmul ℂ, Matrix.smul_mul, Matrix.one_mul]
  convert w652651 ((w652651 (h s m ρ r1 r2) (G.det * (w825663 L ℤ).det * d)).add (v858588 (v858588 (A := (Int.castRingHom ℂ).mapMatrix (w825663 L ℤ).adjugate)
    (B := ((d : ℂ) • (H * w825663 L ℂ))ᵀ) (fun _ _ => w174531 _) fun i j => y j i) (v858588 (A := (Int.castRingHom ℂ).mapMatrix G.adjugate)
      (fun _ _ => w174531 _) y))) q using 1
  rw [Nat.cast_mul, ← Int.cast_natCast, hq, transpose_smul, Matrix.mul_smul, u, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_mul, ← sub_eq_iff_eq_add'.2 id]
  push_cast
  module
end

theorem w314679 (w485162 : F.w814132) : w191386 := by
  refine fun D => ⟨(D.n.factorial * (D.n * (D.n * D.n) + 1) ^ D.n).factorial * (w825663 D.L ℤ).det.natAbs, mul_pos (Nat.factorial_pos _)
    (Int.natAbs_pos.2 fun z => w084195 (R := ℚ) D.mem ((Int.cast_det (w825663 D.L ℤ)).symm.trans (by rw [z, Int.cast_zero]))),
    fun U y a v d N P w109547 w093127 w510753 id p => ?_⟩
  obtain ⟨w617143, w020316⟩ := w141985 w485162 D U y a w109547 w093127 w510753
  have σ := w082310 w109547.1 ((w485162 D _ y).2 w109547).2.1.ge
  obtain ⟨e, w855738 : w071842 D.L e _⟩ := proj (M := v015092 (v657442 D U)) fun w => σ.w258507
  obtain ⟨T, t1, t2⟩ := w094945 D.mem (w210344 w510753.2.1)
  obtain ⟨R⟩ := w767095 _ D.L ℂ T ⟨_, D.mem⟩ (fun s m => (t1 s m).2) t2
  have k := w569646 R σ w855738 (fun b h => sup_le_sup inf_le_left w370057.le (w020316 b fun s m => h s ⟨m.1, t2 (w344644.2 fun t q =>
    Set.mem_of_eq_of_mem (w617143 t (t1 t q).1 s m) T.zero_mem)⟩)) fun t m π q => id π (Algebra.adjoin_le
      (Set.singleton_subset_iff.2 (w510753.2.2 t m.1 (t1 t m.2).1)) q)
  have q : ∀ a b, v027078 D.L (w512442 _ a) (w512442 _ b) = (a ⬝ᵥ w825663 D.L ℚ *ᵥ b : ℚ) := fun a b => by simp [w512442, w825663, mulVec, dotProduct]
  have : P.map (Int.cast : ℤ → ℂ) = (N : ℂ) • e := Matrix.ext fun i j => by
    obtain ⟨p1, p2⟩ := p.2 (Pi.single j 1)
    have := σ.w258507 (sub_mem (Submodule.smul_mem _ (N : ℂ) (w855738.le (w512442 _ (w684624 (Pi.single j 1))))) (w451526 p1))
      ((w121806 (S := LinearMap.ker (w496529 D.L _))).2 fun x m => show v027078 D.L _ _ = 0 by
        rw [← w855738.v509008.1 (w451526 p1), ← mulVec_smul, ← mulVec_sub, w855738.2.1, w855738.v509008.1 (w451526 m), Nat.cast_smul_eq_nsmul, ← map_nsmul,
          ← map_sub, q, ← Nat.cast_smul_eq_nsmul ℚ, p2 x m, Rat.cast_zero])
    simpa [w512442, w684624, mulVec, dotProduct, Pi.single_apply] using congrFun (sub_eq_zero.1 this).symm i
  rw [this, smul_comm]
  exact fun i j => (map_mul v.ν _ _).trans_le (mul_le_of_le_one_right (v.ν.nonneg _) (k i j))

theorem v252668 (B : w427199 n ℂ) (ψ : ℂ → ℂ) (h : ∀ μ, ψ μ = 0 ∨ ψ μ = 1) : ∃ π ∈ adjoin ℂ {B}, π * π = π ∧ w751243 B π ψ := by
  obtain ⟨M, m, a⟩ := w732004 B ψ
  have c := (commute_of_mem_adjoin_self m).symm
  obtain ⟨k, hk⟩ := w179504 (A := M - M ^ 2) fun μ t => by
    obtain ⟨w, w579066, p, χ, q⟩ := w959523 (c.sub_left (c.pow_left 2)) t
    rw [sub_mulVec, pow_two, ← mulVec_mulVec, a χ w q, mulVec_smul, a χ w q] at p
    rcases h χ with r | r <;> simpa [r, w579066] using p.symm
  refine ⟨_, w547646 m (Polynomial.aeval_mem_adjoin_singleton ℂ (p := 1 - (1 - .X ^ (k + 1)) ^ (k + 1)) M), ?_, fun μ w q =>
    (w468006 M _ _ w (a μ w q)).trans (by rcases h μ with r | r <;> simp [r])⟩
  simp only [map_sub, map_pow, map_one, Polynomial.aeval_X]
  exact isIdempotentElem_one_sub_one_sub_pow_pow M _ (by rw [pow_succ, hk, zero_mul])
theorem w305675 : w829697 := by
  classical
  intro n n' L L' T R e e' ψ δ 𝒜 _ ⟨⟨e1, _, e2, _⟩, _, p1, _, p2⟩ h hm π m i
  obtain ⟨f, hf⟩ := w804949 m
  have c := fun s k => (h s k).1
  choose χ hχ using fun j => w750254 R j (y := δ *ᵥ R.z j) fun s k => by
    conv_lhs => rw [← (h s k).2.1, ← w954675.w059037 hm, ((R.w648953 s k).2 j).1, mulVec_smul]
  obtain ⟨b, w747348, w583709⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists T
    (fun p : {p : Fin R.m × Option (Fin R.m) // p.2 ≠ some p.1} => R.α p.1.1 - p.1.2.elim 0 R.α) (by
      rintro ⟨⟨j, _ | l⟩, k⟩
      · simpa using w662698 R j
      · simpa [sub_ne_zero] using w261973 R j l fun q => k (congrArg _ q.symm))
  have q : ψ * ad L ℂ b = ad L' ℂ (ψ *ᵥ b) * ψ := by
    conv_lhs => rw [← p1, Matrix.mul_assoc, ← c b w747348, show ad L ℂ b * e = ad L ℂ (e *ᵥ b) * e from w325698 R (fun t k => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, (R.w648953 b w747348).1 _ (w327595 R c k), (R.w648953 _ (w327595 R c w747348)).1 _ (w327595 R c k)]) fun j => by
        rw [← mulVec_mulVec, ← mulVec_mulVec]
        obtain k | k := w258246 R e1 c j
        · rw [k, ((R.w648953 b w747348).2 j).1, ((R.w648953 _ (w327595 R c w747348)).2 j).1, w507259 R e2 c k w747348]
        · rw [k, mulVec_zero, mulVec_zero], ← Matrix.mul_assoc, p2, Matrix.mul_assoc, p1]
  obtain ⟨π', a1, a2, a3⟩ := v252668 (ad L' ℂ (ψ *ᵥ b)) (fun μ => if μ = 0 ∧ f 1 = 1 ∨ ∃ j, R.α j b = μ ∧ f (χ j) = 1 then 1 else 0)
    fun μ => by split_ifs <;> simp
  have k : ∀ (μ ν : ℂ) w, ad L ℂ b *ᵥ w = μ • w → δ *ᵥ w = ν • w → ((μ = 0 ∧ f 1 = 1 ∨ ∃ j, R.α j b = μ ∧ f (χ j) = 1) ↔ f ν = 1) →
      (ψ * π) *ᵥ w = (π' * ψ) *ᵥ w := fun μ ν w x y o => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, a3 μ _ (by rw [mulVec_mulVec, ← q, ← mulVec_mulVec, x, mulVec_smul]), ← mulVec_smul]
    simp only [o]
    split_ifs with u
    · rw [hf ν w y, u]
    · refine congrArg _ (((smul_eq_zero.1 (?_ : (f ν - 1) • π *ᵥ w = 0)).resolve_left (sub_ne_zero.2 u)).trans (zero_smul _ _).symm)
      rw [sub_smul, one_smul, ← mulVec_smul, ← hf ν w y, mulVec_mulVec, i, sub_self]
  refine ⟨π', Algebra.adjoin_le (Set.singleton_subset_iff.2 (h b w747348).2.2) a1, a2, w325698 R (fun t o => k 0 1 t
    (((R.w648953 b w747348).1 t o).trans (zero_smul ℂ t).symm) ((h t o).2.1.trans (one_smul ℂ t).symm) ⟨fun u => u.elim And.right
      fun ⟨j, x, _⟩ => (w583709 ⟨(j, none), nofun⟩ ((sub_zero _).trans x)).elim, fun u => .inl ⟨rfl, u⟩⟩) fun j => k _ _ _
    ((R.w648953 b w747348).2 j).1 (hχ j) ⟨fun u => u.elim (fun x => (w583709 ⟨(j, none), nofun⟩ ((sub_zero _).trans x.1)).elim) fun ⟨l, x, y⟩ =>
      by_contra fun r => w583709 ⟨(l, some j), fun t => r (Option.some.inj t ▸ y)⟩ (sub_eq_zero.2 x), fun u => .inr ⟨j, rfl, u⟩⟩⟩

end w581521.w248003.w971503
