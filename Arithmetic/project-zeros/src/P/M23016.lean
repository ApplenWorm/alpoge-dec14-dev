module
public import P.M12300
public import P.M35400
import P.M16614

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560 w904492 w388037
variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K}
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (N : Finset (OnePoint K)) (z z' : OnePoint K → w559729 M) (s : OnePoint K)

omit [Infinite K] in
private theorem w654653 (f : ℕ) : (0 : ℝ) < ((p : ℝ≥0) ^ f : ℝ≥0) :=
  NNReal.coe_pos.2 (pos_iff_ne_zero.2 (w306083 p f))

omit [Infinite K] [Fact p.Prime] [CharP K p] [PerfectRing K p] in
private theorem w059362 (f : ℕ) (x : w559729 M) :
    (p : ℝ≥0) ^ (f + f) • x = ((p ^ f : ℕ) : ℝ≥0) • ((p : ℝ≥0) ^ f • x) := by
  rw [smul_smul]
  congr 1
  push_cast
  ring

theorem w957143 {M' : w322504.{0} K} (d : w322504.w976979 M M') (s') :
    w225675 (w926984 p N z s) ≤ w225675 (w926984 p N (fun v => d.w392085 (z v)) s') := by
  have key : ∀ f, w225675 (w926984 p N (fun v => w501155 p f (z v)) s) ≤
      w225675 (w926984 p N (fun v => d.w392085 (w501155 p f (z v))) s') := by
    intro f
    obtain ⟨D, hD⟩ := w172938 p N f z
    obtain ⟨D', hD'⟩ := w844463 p N f (y := fun v => d.w392085 (w501155 p f (z v))) fun v _ =>
      ⟨p ^ f * f, by rw [← d.w547964]; exact w388037.w374423 d (w419663 p f (z v))⟩
    have h := w761647 d D D' (hD'.g.trans hD.g.symm)
        (fun v => by rw [hD'.z, hD.z, d.w547964])
      _ _ (w420380 (v485831 p f s)) (w420380 (v485831 p f s'))
    rw [hD.fib, hD'.fib, w889675, w889675] at h
    exact le_of_mul_le_mul_left h (w654653 p f)
  have cn : Continuous (w225675 : w559729 M → ℝ) := continuous_id.dist continuous_const
  have w414245 : Continuous (w225675 : w559729 M' → ℝ) := continuous_id.dist continuous_const
  have lo := (cn.tendsto _).comp (w673148 p N z s)
  have hi := (w414245.tendsto _).comp (w102451 p N (y := fun f v => d.w392085 (w501155 p f (z v)))
    (fun v _ => (d.w178083.continuous.tendsto _).comp (w293448 p (z v))) s')
  exact le_of_tendsto_of_tendsto' lo hi key

theorem w275538 {n n' : w559729 M} (hn : w560912.w880964 n n') (hk : ∀ v ∈ N, w560912.w746031 n n' (z v)) :
    w560912.w746031 n n' (w926984 p N z s) := fun a =>
  w922036 p N (𝒟 := {S | w560912.w911999 n n' S}) hn.w426676.2.1 hn.w426676.1
    hn.w426676.2.2.2.2 (fun D hD q hq b =>
        w107194 n n' hn D (fun v => hD v) q hq b) hk s a

omit [Infinite K] in
private theorem w401624 {φ : ℝ → ℝ} (h : w560912.w143928 φ) (x : w559729 M) {a c : ℝ}
    (hc : ∀ b, a ≤ φ b ↔ c ≤ b) :
    (w560912.comp φ h x).step a = x.step c := by
  rw [w560912.w900059]
  exact le_antisymm (iSup₂_le fun b hb => x.anti ((hc b).1 hb))
      (le_iSup₂_of_le c ((hc c).2 le_rfl) le_rfl)

private theorem w877226 {φ : ℝ → ℝ} (h : w560912.w143928 φ) : w560912.w143928 fun a => -φ (-a) :=
  ⟨fun _ _ hab => neg_le_neg (h.mono (neg_le_neg hab)), h.w127987.imp fun _ hC a =>
      by simpa using hC (-a)⟩

private theorem w367346 : w560912.w143928 fun a : ℝ => ((⌊a⌋ : ℤ) : ℝ) :=
  ⟨fun _ _ h => Int.cast_le.2 (Int.floor_mono h), 1, fun a => abs_le.2
    ⟨by linarith [Int.lt_floor_add_one a, neg_abs_le a], by linarith [Int.floor_le a, le_abs_self a]⟩⟩

private theorem w745800 (t : ℝ≥0) : w560912.w143928 fun a => (t : ℝ) * a :=
  ⟨fun _ _ h => mul_le_mul_of_nonneg_left h t.2, t, fun a => by
    rw [abs_mul, NNReal.abs_eq]; exact mul_le_mul_of_nonneg_left (by linarith [abs_nonneg a]) t.2⟩

private theorem w571686 (A : ℝ≥0) : w560912.w143928 fun a => max (-(A : ℝ)) (min A a) :=
  ⟨fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h), A, fun a =>
    (abs_le.2 ⟨le_max_left _ _, max_le (by linarith [A.2]) (min_le_left _ _)⟩).trans
      (le_mul_of_one_le_right A.2 (by linarith [abs_nonneg a]))⟩

omit [Infinite K] in
private theorem w137357 (x : w559729 M) : x.v189190 1 0 one_pos = w560912.comp _ w367346 x :=
  w560912.ext (funext fun a => by
    rw [w560912.w722726, w401624 _ x fun b => Int.ceil_le.symm.trans Int.le_floor]
    simp)

omit [CharP K p] [PerfectRing K p] in
private theorem w942362 (f : ℕ) (x : ℝ≥0) :
    (p : ℝ≥0) ^ (f + f) * (x / (p : ℝ≥0) ^ f) = x * (p : ℝ≥0) ^ f := by
  have := w306083 p f
  rw [pow_add]
  field_simp

private theorem w614105 {n n' : w559729 M} (hn : w560912.w880964 n n')
    (hk : ∀ v ∈ N, w560912.w746031 n n' (z v)) (f : ℕ)
    (m : OnePoint K → ℕ) :
    w926984 p N (fun v => w501155 p f (z v) ⊞₂ (m v / p ^ f : ℝ≥0) • w501155 p f n) s =
      w926984 p N (fun v => w501155 p f (z v)) s ⊞₂ (∑ v ∈ N, m v / p ^ f : ℝ≥0) • w501155 p f n := by
  have l₁ := w745800 ((p : ℝ≥0) ^ f)
  have l₂ := w571686 ((p ^ f * f : ℕ) : ℝ≥0)
  have e : (p : ℝ≥0) ^ f • w501155 p f n = w560912.comp _ w367346 (w560912.comp _ l₂ (w560912.comp _ l₁ n)) := by
    rw [w848454, w381057, w137357, w560912.w789865 _ l₂, w560912.w141597 _ l₁]
  have o₁ := hn.comp _ l₁ (w877226 l₁)
  have o₂ := o₁.comp _ l₂ (w877226 l₂)
  have w224517 := o₂.comp _ w367346 (w877226 w367346)
  rw [← e] at w224517
  let c : v174840 M := ⟨_, _, p ^ f * f, w224517, w419663 p f n⟩
  have sub : ∀ S, w560912.w911999 n n' S → w560912.w911999 c.z c.z' S := fun S hS => by
    show w560912.w911999 ((p : ℝ≥0) ^ f • w501155 p f n) _ S
    rw [e]
    exact o₂.w718488 _ _ (w877226 w367346)
      (o₁.w718488 _ _ (w877226 l₂) (hn.w718488 _ _ (w877226 l₁) hS))
  have w776711 : ∀ v ∈ N, w560912.w746031 c.z c.z' (w501155 p f (z v)) := fun v w573381 a =>
    w931825 p (𝒟 := {S | w560912.w911999 c.z c.z' S}) w224517.w426676.2.1
        w224517.w426676.1
      (fun b => sub _ (hk v w573381 b)) f a
  have w445233 : ∀ v, (p : ℝ≥0) ^ (f + f) • (w501155 p f (z v) ⊞₂ (m v / p ^ f : ℝ≥0) • w501155 p f n) =
      (p : ℝ≥0) ^ (f + f) • w501155 p f (z v) ⊞₂ (m v : ℝ≥0) • c.z := fun v => by
    show _ = _ ⊞₂ (m v : ℝ≥0) • ((p : ℝ≥0) ^ f • w501155 p f n)
    rw [w658576, smul_smul, smul_smul, w942362]
  obtain ⟨D, hD⟩ := w844463 p N (f + f) (y := fun v => w501155 p f (z v)) fun v _ =>
    ⟨_, by rw [w059362]; exact (w419663 p f (z v)).smul _⟩
  obtain ⟨D', hD'⟩ := w844463 p N (f + f)
    (y := fun v => w501155 p f (z v) ⊞₂ (m v / p ^ f : ℝ≥0) • w501155 p f n) fun v _ =>
    ⟨_, by rw [w445233, w059362]; exact ((w419663 p f (z v)).smul
        _).box ((w419663 p f n).smul _)⟩
  have box := w095113 c D D' (hD'.g.trans hD.g.symm)
    (fun v => by rw [hD.z v]; exact c.w224517.w426290 (w776711 _ (w651890 N v)) _)
    (fun v => m (v272779 N v)) (fun v => by rw [hD'.z v, hD.z v]; exact w445233 _) _
        (w420380 (v485831 p (f + f) s))
  rw [hD'.fib, hD.fib] at box
  refine w823548 (w306083 p (f + f)) ?_
  rw [box, w658576]
  congr 1
  have hs : ∑ v, ((m (v272779 N v) : ℕ) : ℝ≥0) = ∑ w ∈ N, (m w : ℝ≥0) := w607899 N fun w =>
      (m w : ℝ≥0)
  show _ • ((p : ℝ≥0) ^ f • w501155 p f n) = _
  rw [smul_smul, smul_smul, Nat.cast_sum, hs, ← Finset.sum_div, w942362]

theorem w406516 {n n' : w559729 M} (hn : w560912.w880964 n n') (hk : ∀ v ∈ N, w560912.w746031 n n' (z v))
    (a : OnePoint K → ℝ≥0) :
    w926984 p N (fun v => z v ⊞₂ a v • n) s = w926984 p N z s ⊞₂ (∑ v ∈ N, a v) • n := by
  have lhs := w102451 p N (y := fun f v => w501155 p f (z v) ⊞₂
      (⌊(a v : ℝ) * p ^ f⌋₊ / p ^ f : ℝ≥0) • w501155 p f n) (fun v _ => w388037.w369078
    (w293448 p (z v)) (w388037.w279163 (w460202 p (a v)) (w293448 p n))) s
  have rhs := w388037.w369078 (w673148 p N z s) (w388037.w279163
    (tendsto_finsetSum N fun v _ => w460202 p (a v)) (w293448 p n))
  exact tendsto_nhds_unique lhs (rhs.congr fun f =>
    (w614105 p N z s hn hk f fun v => ⌊(a v : ℝ) * p ^ f⌋₊).symm)

private theorem w543986 {𝒱 : Set (v885827 M)} {y : OnePoint K → w559729 M}
    (hy : ∀ v ∈ N, ∀ a, v747052.v968609 𝒱 Unit ((y v).step a)) {f : ℕ} {D : v999155 M N.card}
        (hD : w302273 p N f (fun v => w501155 p f (y v)) D) (v : Fin N.card) (a : ℝ) :
    v747052.v968609 𝒱 Unit ((D.z v).step a) := by
  rw [hD.z v, w560912.w927538 (w306083 p f)]
  exact w931825 p (𝒟 := {S | v747052.v968609 𝒱 Unit S}) (v747052.v968609.top Unit) (v747052.v968609.bot Unit)
    (hy _ (w651890 N v)) f _

theorem w116213 {𝒰 𝒰' : Set (v885827 M)} (h : Indep 𝒰 𝒰')
    (hz : ∀ v ∈ N, ∀ a, v747052.v968609 𝒰 Unit ((z v).step a))
    (hz' : ∀ v ∈ N, ∀ a, v747052.v968609 𝒰' Unit ((z' v).step a)) :
    w926984 p N (fun v => z v ⊞₂ z' v) s = w926984 p N z s ⊞₂ w926984 p N z' s := by
  have key : ∀ f, w926984 p N (fun v => w501155 p f (z v) ⊞₂ w501155 p f (z' v)) s =
      w926984 p N (fun v => w501155 p f (z v)) s ⊞₂ w926984 p N (fun v => w501155 p f (z' v)) s := by
    intro f
    obtain ⟨E, hE⟩ := w172938 p N f z
    obtain ⟨E', w745764⟩ := w172938 p N f z'
    obtain ⟨E'', w005286⟩ := w844463 p N f
        (y := fun v => w501155 p f (z v) ⊞₂ w501155 p f (z' v)) fun v _ =>
      ⟨_, by rw [w658576]; exact (w419663 p f (z v)).box (w419663 p f (z' v))⟩
    have sum := w904492.add h E E' E'' (w543986 p N hz hE) (w543986 p N hz' w745764)
      ⟨w745764.g.trans hE.g.symm, w005286.g.trans hE.g.symm⟩
          (fun v => by rw [w005286.z, hE.z, w745764.z, w658576])
      _ (w420380 (v485831 p f s))
    rw [w005286.fib, hE.fib, w745764.fib, ← w658576] at sum
    exact w823548 (w306083 p f) sum
  exact tendsto_nhds_unique (w102451 p N
      (fun v _ => w388037.w369078 (w293448 p (z v))
      (w293448 p (z' v))) s)
    ((w388037.w369078 (w673148 p N z s) (w673148 p N z' s)).congr
        fun f => (key f).symm)

end w357961.w080701
