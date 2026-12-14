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

private theorem w555958 (a : K) : w004295 (a : OnePoint K) = !![1, -a; 0, 1] := rfl

variable {D : v999155 M k} {b : Fin k → K}
theorem w650245 (v : Fin k) : Antitone (w501155 D v) := fun _ _ h => w319274 ((D.z v).anti (Int.cast_le.2 h))
theorem w559019 (v : Fin k) (a : ℤ) (ha : (D.R v : ℤ) < a) : w501155 D v a = ⊥ := by
  have hle := v747052.Sub.v186788.1 ((D.z v).anti (by exact_mod_cast ha : (D.R v : ℝ) + 1 ≤ a))
  rw [(D.int v).2.2] at hle
  refine eq_bot_iff.2 fun x hx => ?_
  simpa [Submodule.mem_bot, funext_iff] using hle (w963079.1 hx)

variable (hg : ∀ v, D.g v = w004295 (b v : OnePoint K))
include hg
theorem w456485 : Function.Injective b := by
  intro v w h
  by_contra hvw
  simpa [hg, w555958, h] using D.w560302 hvw
theorem w712082 : D.w524508 = w119898 b fun v => 2 * D.R v := by
  refine Finset.prod_congr rfl fun v _ => ?_
  simp [hg v, w555958, w881701, sub_eq_add_neg]
theorem w176946 {e : ℕ} {x : Fin e → M.W} : x ∈ (D.w915440 e).1 ↔ ∀ v, ∃ u : Fin e → M.W,
    (∀ j : Fin e, u j ∈ w501155 D v (D.R v - (j : ℕ))) ∧ v089970 M.W (w741098 (w004295 (b v : OnePoint K)) e) u = x := by
  rw [v999155.w915440, ← Finset.inf_univ_eq_iInf, v747052.Sub.w257107, Finset.inf_univ_eq_iInf, Submodule.mem_iInf]
  refine forall_congr' fun v => ?_
  rw [← hg v, v747052.Sub.v501117]
  refine exists_congr fun u => and_congr_left' ?_
  simp only [w380618, w501155, w963079]
  push_cast
  rfl

theorem w664654 {e : ℕ} {x : Fin e → M.W} (hx : x ∈ (D.w915440 e).1) {c : ℤ} (hc : c + e ≤ D.w492462 + 1) :
    w380327 b (w501155 D) c ((w455305 (w119898 b D.R))⁻¹ • v602423 K e x) := by
  refine ⟨fun v => ?_, fun s hs => w771770 (v400669 (w400947 D.R hs))
    (by rw [w015062]; exact sum_mem fun i _ => w500313 (w947661 s _) trivial), ?_⟩
  · obtain ⟨u, hu, rfl⟩ := (w176946 hg).1 hx v
    obtain ⟨q, w190203, w158248⟩ := w317444 D.R (w456485 hg) v
    rw [w340663, Finset.smul_sum]
    refine sum_mem fun j _ => ?_
    have e1 : (w455305 (w119898 b D.R))⁻¹ * w455305 ((X - C (b v)) ^ (j : ℕ)) =
        w317477 (b v) ^ (-((D.R v : ℤ) - (j : ℕ))) * (w455305 q)⁻¹ := by
      rw [w158248, map_mul, map_pow, map_pow, w139101, neg_sub, zpow_sub₀ (w180051 _), zpow_natCast, zpow_natCast]
      field_simp
    rw [smul_tmul', smul_eq_mul, e1, ← smul_eq_mul, ← smul_tmul']
    exact w266198 _ (v400669 w190203) (hu j)
  · rw [smul_smul, w015062, Finset.smul_sum]
    refine sum_mem fun i _ => ?_
    rw [smul_tmul', smul_eq_mul, mul_assoc, inv_mul_eq_div]
    refine w500313 (w614461 c (w435104 b D.R) ?_) trivial
    rw [natDegree_X_pow, w098014]
    simp only [v999155.w492462] at hc
    omega

theorem w274926 {e : ℕ} {x : Fin e → M.W} (hx : x ∈ (D.w915440 e).1) {c : ℤ} (hc : c + e ≤ D.w492462 + 1) :
    v602423 K e x ∈ gen b (w501155 D) c := by
  exact (Submodule.smul_mem_iff _ (inv_ne_zero (w696953 (w435104 _ _)))).1
    (Submodule.subset_span (s := {w | w380327 b (w501155 D) c w}) (w664654 hg hx hc))

theorem w168803 {e e' : ℕ} (he : e ≤ e') {x : Fin e' → M.W} (hx : x ∈ (D.w643321 e e').1) {c : ℤ}
    (hc : c + e ≤ D.w492462 + 1) : v602423 K e' x ∈ gen b (w501155 D) c := by
  rw [v999155.w643321, w322504.v958654] at hx
  refine Submodule.iSup_induction _ (motive := fun x => v602423 K e' x ∈ gen b (w501155 D) c) hx (fun i y hy => ?_)
    (by simp) (fun _ _ hy hy' => by simpa using add_mem hy hy')
  obtain ⟨x0, hx0, rfl⟩ := v747052.Sub.v501117.1 hy
  rw [w497324 (by rw [natDegree_X_pow]; omega)]
  exact Submodule.smul_mem _ _ (w274926 hg hx0 hc)

theorem w136583 {e : ℕ} {y : Fin e → M.W} (hy : y ∈ (D.w977455 e e).1) {c : ℤ} (hc : c + e ≤ D.w492462 + 1) :
    v602423 K e y ∈ gen b (w501155 D) c := by
  have h := w168803 hg ((min_le_left _ _).trans (Nat.le_add_right e (2 * D.w492462))) hy
    (c := c) (by push_cast; omega)
  rw [w497324 (le_of_eq (by rw [w712082 hg, w098014, v999155.w492462, Finset.mul_sum]))] at h
  exact (Submodule.smul_mem_iff _ (w696953 (w712082 hg ▸ w435104 _ _))).1 h

theorem w907199 {e : ℕ} (v : Fin k) {u : Fin e → M.W} {w} (hw : w ∈ w156585 (b v) (w501155 D v))
    (h : ∑ j : Fin e, w455305 ((X - C (b v)) ^ (j : ℕ)) ⊗ₜ[K] u j = w455305 (w119898 b D.R) • w) (j : Fin e) :
    u j ∈ w501155 D v (D.R v - (j : ℕ)) := by
  by_contra hj
  obtain ⟨φ, w827762, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hj inferInstance
  have w018247 : ∀ y ∈ w501155 D v (D.R v - (j : ℕ)), φ y = 0 := fun y hy => by
    simpa [hφ] using Submodule.mem_map_of_mem (f := φ) hy
  have hO := w663109 (w650245 v) w018247 hw
  obtain ⟨q, -, w158248⟩ := w317444 D.R (w456485 hg) v
  have w734129 := congrArg (co φ) h
  rw [w169741, LinearMap.map_smul, w158248, map_mul, map_pow, w139101, smul_eq_mul] at w734129
  have hR : w317477 (b v) ^ D.R v = w317477 (b v) ^ ((j : ℕ) + 1) * w317477 (b v) ^ (((D.R v : ℤ) - (j : ℕ)) - 1) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (w180051 _)]; congr 1; push_cast; ring
  refine w827762 (w479895 (fun i => φ (u i)) j (w928797 (mul_mem (w947661 _ q) hO) ?_))
  rw [w734129, hR]; ring

variable [IsAlgClosed K]
theorem w884257 {c : ℤ} {w} (hw : w380327 b (w501155 D) c w) {e : ℕ} (he : (D.w492462 : ℤ) < c + e) :
    ∃ x ∈ (D.w915440 e).1, v602423 K e x = w455305 (w119898 b D.R) • w := by
  have hP := w696953 (w435104 b D.R)
  have hreg : ∀ s : K, w455305 (w119898 b D.R) • w ∈ w882759 (s : OnePoint K) (⊤ : Submodule K M.W) := fun s => by
    by_cases hs : ∃ v, s = b v
    · obtain ⟨v, rfl⟩ := hs
      obtain ⟨q, -, w158248⟩ := w317444 D.R (w456485 hg) v
      rw [w158248, map_mul, map_pow, w139101, mul_comm, mul_smul]
      exact w771770 (w947661 _ _) (w558607 (w559019 v) (hw.node v))
    · exact w771770 (w947661 _ _) (hw.off s (not_exists.1 hs))
  obtain ⟨e0, y, hy⟩ := w513030 hreg
  have hinf : (RatFunc.X ^ c * (w455305 (w119898 b D.R))⁻¹) • v602423 K e0 y ∈ w882759 OnePoint.infty (⊤ : Submodule K M.W) := by
    rw [← hy, mul_smul, inv_smul_smul₀ hP]; exact hw.infty
  obtain ⟨x, hx⟩ := w661571 y (w435104 b D.R) (by rw [w098014]; exact he) hinf
  refine ⟨x, (w176946 hg).2 fun v => ?_, hx.trans hy.symm⟩
  have w266882 : v089970 M.W (w741098 (w004295 (b v : OnePoint K)) e)
      (v089970 M.W (w741098 (w004295 ((-b v : K) : OnePoint K)) e) x) = x := by
    rw [w240270, ← w582074, show w004295 ((-b v : K) : OnePoint K) * w004295 (b v : OnePoint K) = 1 by
      simp [w555958, Matrix.one_fin_two], w593872, v834731]
  refine ⟨_, fun j => w907199 hg v (hw.node v) ?_ j, w266882⟩
  rw [← w340663, w266882, hx, hy]

theorem w854777 {c : ℤ} {w} (hw : w ∈ gen b (w501155 D) c) {s : K} {x : M.W} (hx : w559344 s w x) :
    x ∈ v602622 ((D.v565840.v892529 (s, 1)).step c) := by
  have hle : gen b (w501155 D) c ≤ clear (D.w629235 (D.v498322 c)).sat.mul := by
    refine Submodule.span_le.2 fun w' hw' => ?_
    obtain ⟨y, hy, hy'⟩ := w884257 hg hw' (e := D.v498322 c) (by simp only [v999155.v498322, Int.ceil_intCast]; omega)
    exact ⟨w119898 b D.R, w435104 _ _, D.v498322 c, y, v747052.Sub.v186788.1 (D.w194391 le_rfl) hy, hy'.symm⟩
  rw [w569116.v892529, w023178.w120855]
  exact w168149 (D.w629235 (D.v498322 c)) (hle hw) hx

theorem w211147 {c : ℤ} {s : K} {x : M.W} (hx : x ∈ v602622 ((D.v565840.v892529 (s, 1)).step c)) :
    ∃ w ∈ gen b (w501155 D) c, w559344 s w x := by
  rw [w569116.v892529, w023178.w120855] at hx
  change x ∈ v602622 ((D.w629235 (D.v498322 c)).v892529 (s, 1)) at hx
  rw [v999155.w515711 _ _ (by simp : ((s, 1) : K × K) ≠ 0), w963079, v747052.Sub.v501117] at hx
  obtain ⟨y, hy, hxy⟩ := hx
  refine ⟨v602423 K (D.v498322 c) y, ?_, ?_⟩
  · by_cases h : c + (D.v498322 c : ℤ) ≤ D.w492462 + 1
    · exact w136583 hg hy h
    · have h0 : D.v498322 c = 0 := by simp only [v999155.v498322, Int.ceil_intCast] at h ⊢; omega
      rw [w015062, Finset.sum_eq_zero  fun i _ => absurd i.isLt (by omega)]
      exact zero_mem _
  · simpa only [hxy] using w715161 s (D.v498322 c) y

end w357961.w080701.w755553
