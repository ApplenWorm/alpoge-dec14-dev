module

public import P.M77634
public import P.M26028
import P.M60539

@[expose] public section

open Polynomial TensorProduct
noncomputable section
namespace w357961.w080701.w755553
open w904492
variable {K : Type} [Field K] {M : w322504.{0} K} {k : ℕ}

def w501155 (D : v999155 M k) (v : Fin k) (a : ℤ) : Submodule K M.W := v602622 ((D.z v).step a)

variable {D : v999155 M k} {b : Fin k → K}
theorem w650245 (v : Fin k) : Antitone (w501155 D v) := fun _ _ h => w319274 ((D.z v).anti (Int.cast_le.2 h))
theorem w559019 (v : Fin k) (a : ℤ) (ha : (D.R v : ℤ) < a) : w501155 D v a = ⊥ := by
  have h : (D.z v).step a ≤ ⊥ := (D.int v).2.2 ▸ (D.z v).anti (by exact_mod_cast ha)
  exact bot_unique fun x hx => congrFun (show (fun _ : Unit => x) = 0 from h hx) ()

variable (hg : ∀ v, D.g v = w004295 (b v : OnePoint K))
include hg
theorem w456485 : Function.Injective b := fun v w h => by_contra fun w713276 => by
  simpa [hg, w004295, h] using D.w560302 w713276
theorem w712082 : D.w524508 = w119898 b fun v => 2 * D.R v :=
  Finset.prod_congr rfl fun v _ => by simp [hg, w881701, w004295, sub_eq_add_neg]
theorem w176946 {e : ℕ} {x : Fin e → M.W} : x ∈ (D.w915440 e).1 ↔ ∀ v, ∃ u : Fin e → M.W,
    (∀ j : Fin e, u j ∈ w501155 D v (D.R v - (j : ℕ))) ∧ v089970 M.W (w741098 (w004295 (b v : OnePoint K)) e) u = x := by
  rw [v999155.w915440, ← Finset.inf_univ_eq_iInf, v747052.Sub.w942522]
  simp only [Finset.mem_univ, forall_const, v747052.Sub.v501117, w380618, hg, w501155, w963079, Int.cast_sub, Int.cast_natCast]

theorem w664654 {e : ℕ} {x : Fin e → M.W} (hx : x ∈ (D.w915440 e).1) {c : ℤ} (hc : c + e ≤ D.w492462 + 1) :
    w380327 b (w501155 D) c ((w455305 (w119898 b D.R))⁻¹ • v602423 K e x) := by
  refine ⟨fun v => ?_, fun s hs => w771770 (v400669 (w400947 _ hs)) (w570167 (w715161 s e x)),
    ?_⟩
  · obtain ⟨u, hu, rfl⟩ := (w176946 hg).1 hx v
    obtain ⟨q, hq, e⟩ := w317444 D.R (w456485 hg) v
    rw [w340663, Finset.smul_sum]
    refine sum_mem fun j _ => ?_
    convert w266198 _ (v400669 hq) (hu j) using 1
    rw [smul_tmul', smul_tmul', e, map_mul, map_pow, map_pow, w139101, neg_sub, zpow_sub₀ (w180051 _),
      zpow_natCast, zpow_natCast, smul_eq_mul, smul_eq_mul]
    congr 1; ring
  · rw [w015062, smul_smul, Finset.smul_sum]
    refine sum_mem fun j _ => ?_
    rw [smul_tmul', smul_eq_mul, mul_assoc, mul_comm _⁻¹, ← div_eq_mul_inv]
    refine w500313 (w614461 c (w435104 _ _) ?_) trivial
    rw [natDegree_X_pow, w098014]
    have := j.2
    rw [v999155.w492462] at hc
    omega

theorem w274926 {e : ℕ} {x : Fin e → M.W} (hx : x ∈ (D.w915440 e).1) {c : ℤ} (hc : c + e ≤ D.w492462 + 1) :
    v602423 K e x ∈ gen b (w501155 D) c :=
  (Submodule.smul_mem_iff _ (inv_ne_zero (w696953 (w435104 b D.R)))).1
    (Submodule.subset_span (w664654 hg hx hc))

theorem w168803 {e e' : ℕ} (he : e ≤ e') {x : Fin e' → M.W} (hx : x ∈ (D.w643321 e e').1) {c : ℤ}
    (hc : c + e ≤ D.w492462 + 1) : v602423 K e' x ∈ gen b (w501155 D) c := by
  have w513829 : (D.w643321 e e').1 ≤ ((gen b (w501155 D) c).restrictScalars K).comap (v602423 K e') := by
    rw [v999155.w643321, ← Finset.sup_univ_eq_iSup, v747052.Sub.w797022]
    refine Finset.sup_le fun i _ => ?_
    rintro _ ⟨γ, hγ, rfl⟩
    have hi : e + (X ^ (i : ℕ) : K[X]).natDegree ≤ e' := by
      have := i.2
      rw [natDegree_X_pow]; omega
    rw [Submodule.mem_comap, w497324 hi]
    exact Submodule.smul_mem (gen b (w501155 D) c) _ (w274926 hg hγ hc)
  exact w513829 hx

theorem w136583 {e : ℕ} {y : Fin e → M.W} (hy : y ∈ (D.w977455 e e).1) {c : ℤ} (hc : c + e ≤ D.w492462 + 1) :
    v602423 K e y ∈ gen b (w501155 D) c := by
  have h := w168803 hg (c := c) (by omega) (v747052.Sub.v205885.1 hy) (by omega)
  rw [w712082 hg, w497324 (by simp [w098014, v999155.w492462, Finset.mul_sum])] at h
  exact (Submodule.smul_mem_iff _ (w696953 (w435104 _ _))).1 h

theorem w907199 {e : ℕ} (v : Fin k) {u : Fin e → M.W} {w} (hw : w ∈ w156585 (b v) (w501155 D v))
    (h : ∑ j : Fin e, w455305 ((X - C (b v)) ^ (j : ℕ)) ⊗ₜ[K] u j = w455305 (w119898 b D.R) • w) (j : Fin e) :
    u j ∈ w501155 D v (D.R v - (j : ℕ)) := by
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun φ hφ => ?_
  obtain ⟨q, -, e⟩ := w317444 D.R (w456485 hg) v
  have hr := w663109 (w650245 v) ((Submodule.mem_dualAnnihilator φ).1 hφ) hw
  refine w479895 (c := b v) (fun j => φ (u j)) j
    (w928797 (mul_mem (w947661 (b v) q) hr) ?_)
  have hu : w317477 (b v) ^ D.R v = w317477 (b v) ^ ((j : ℕ) + 1) * w317477 (b v) ^ ((D.R v : ℤ) - (j : ℕ) - 1) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (w180051 _)]
    congr 1; push_cast; ring
  rw [← w169741, h, map_smul, e, map_mul, map_pow, w139101, hu, smul_eq_mul]
  ring

variable [IsAlgClosed K]
theorem w884257 {c : ℤ} {w} (hw : w380327 b (w501155 D) c w) {e : ℕ} (he : (D.w492462 : ℤ) < c + e) :
    ∃ x ∈ (D.w915440 e).1, v602423 K e x = w455305 (w119898 b D.R) • w := by
  have hP := w696953 (w435104 b D.R)
  obtain ⟨e', y, hy⟩ := w513030 (w := w455305 (w119898 b D.R) • w) fun s => by
    by_cases hs : ∀ v, s ≠ b v
    · exact w771770 (w947661 s _) (hw.off s hs)
    · obtain ⟨v, rfl⟩ : ∃ v, s = b v := by simpa using hs
      obtain ⟨q, -, e⟩ := w317444 D.R (w456485 hg) v
      rw [e, mul_comm, map_mul, mul_smul, map_pow, w139101]
      exact w771770 (w947661 _ q) (w558607  (w559019 v) (hw.node v))
  obtain ⟨x, hx⟩ := w661571 y (w435104 b D.R) (c := c) (e := e) (by rwa [w098014])
    (by rw [← hy, mul_smul, inv_smul_smul₀ hP]; exact hw.infty)
  refine ⟨x, (w176946 hg).2 fun v => ?_, hx.trans hy.symm⟩
  have hd : IsUnit (w741098 (w004295 (b v : OnePoint K)) e).det :=
    (w879700 (by rw [w554659]; exact one_ne_zero) e).isUnit
  have hu : v089970 M.W (w741098 (w004295 (b v : OnePoint K)) e)
      (v089970 M.W (w741098 (w004295 (b v : OnePoint K)) e)⁻¹ x) = x := by
    rw [w240270, Matrix.mul_nonsing_inv _ hd, v834731]
  exact ⟨_, w907199 hg v (hw.node v) (by rw [← w340663, hu, hx, hy]), hu⟩

theorem w854777 {c : ℤ} {w} (hw : w ∈ gen b (w501155 D) c) {s : K} {x : M.W} (hx : w559344 s w x) :
    x ∈ v602622 ((D.v565840.v892529 (s, 1)).step c) := by
  refine w168149 (D.w629235 (D.v498322 c)) ((Submodule.span_le (p := clear _)).2 (fun w hw => ?_) hw) hx
  obtain ⟨y, hy, e⟩ := w884257 hg hw (e := D.v498322 c) (by rw [v999155.v498322, Int.ceil_intCast]; omega)
  exact ⟨_, w435104 b D.R, _, y, D.w194391 le_rfl hy, e.symm⟩

theorem w211147 {c : ℤ} {s : K} {x : M.W} (hx : x ∈ v602622 ((D.v565840.v892529 (s, 1)).step c)) :
    ∃ w ∈ gen b (w501155 D) c, w559344 s w x := by
  rw [D.w567093, D.w515711 _ (by simp)] at hx
  obtain ⟨y, hy, e⟩ := hx
  refine ⟨_, ?_, (show _ = x from congrFun e ()) ▸ w715161 s _ y⟩
  rcases le_or_gt (c + D.v498322 c) (D.w492462 + 1) with hc | hc
  · exact w136583 hg hy hc
  · have h₀ : D.v498322 c = 0 := by rw [v999155.v498322, Int.ceil_intCast] at hc ⊢; omega
    have : IsEmpty (Fin (D.v498322 c)) := h₀ ▸ Fin.isEmpty
    simp [w015062]

end w357961.w080701.w755553
