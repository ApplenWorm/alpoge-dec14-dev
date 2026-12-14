import P.M91705
import P.M23272
import P.M12801
import P.M83655

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492
open w439130.w966260.v542217 (w007973)
open w439130.V.v748001 (w714333 w130144)
open Fintype (card)
open w934357

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

omit [Fact p.Prime] in
private lemma w723432 (a b : v174850 fun _ : Fin 1 => m + 1) :
    v957260 p (1 : Fin 1 → ℝ) (a + b) = v957260 p (1 : Fin 1 → ℝ) a + v957260 p (1 : Fin 1 → ℝ) b := by
  unfold v957260
  exact map_add _ _ _

private lemma w441235 {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (N : ℝ → Submodule K S) (hN : Monotone N) (h1 : (1 : S) ∈ N 0)
    (hmul : ∀ a b y z, y ∈ N a → z ∈ N b → y * z ∈ N (a + b)) (d : ℕ)
    (P : v129527 S fun _ : Fin 1 => m + 1) (hP : ∀ J, P.coeff J ∈ N d) (k : ℕ) :
    ∀ J, (P ^ k).coeff J ∈ N (k * d : ℕ) := by
  classical
  induction k with
  | zero =>
    intro J
    rw [pow_zero, coeff_one]
    split_ifs
    · simpa using h1
    · exact Submodule.zero_mem _
  | succ k ih =>
    intro J
    rw [pow_succ', coeff_mul]
    refine Submodule.sum_mem _ fun q _ => ?_
    exact hN (le_of_eq (by push_cast; ring)) (hmul _ _ _ _ (hP q.1) (ih q.2))

omit [Fact p.Prime] in
private lemma w990949 {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (N : ℝ → Submodule K S) (hN : Monotone N) (h1 : (1 : S) ∈ N 0)
    (hmul : ∀ a b y z, y ∈ N a → z ∈ N b → y * z ∈ N (a + b)) (𝔅 : Submodule K S) (d : ℕ)
    (P : v129527 S fun _ : Fin 1 => m + 1) (hP : ∀ J, P.coeff J ∈ N d)
    (hB : ∀ J, v957260 p (1 : Fin 1 → ℝ) J ≤ 1 → P.coeff J ∈ 𝔅) (c : ℕ) :
    ∀ J, v957260 p (1 : Fin 1 → ℝ) J ≤ (c + 1 : ℕ) →
        (P ^ (c + 1)).coeff J ∈ 𝔅 * N ((c + 1) * d : ℕ) := by
  classical
  have hNN : ∀ a b, N a * N b ≤ N (a + b) := fun a b =>
    Submodule.mul_le.mpr fun y hy z hz => hmul _ _ _ _ hy hz
  induction c with
  | zero =>
    intro J w513829
    rw [zero_add, pow_one]
    have hb := hB J (by simpa using w513829)
    have w860464 : (1 : S) ∈ N ((0 + 1) * d : ℕ) := hN (by positivity) h1
    simpa using Submodule.mul_mem_mul hb w860464
  | succ c ih =>
    intro J w513829
    rw [pow_succ', coeff_mul]
    refine Submodule.sum_mem _ fun q hq => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    have w081924 : v957260 p (1 : Fin 1 → ℝ) J = v957260 p 1 q.1 + v957260 p 1 q.2 := by
      rw [← hq]; exact w723432 _ _
    by_cases w813849 : v957260 p (1 : Fin 1 → ℝ) q.1 ≤ 1
    · have hm := Submodule.mul_mem_mul (hB _ w813849)
        (w441235 N hN h1 hmul d P hP (c + 1) q.2)
      refine mul_le_mul' le_rfl (hN ?_) hm
      push_cast; nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    · have h2 : v957260 p (1 : Fin 1 → ℝ) q.2 ≤ (c + 1 : ℕ) := by
        push_cast at w513829 ⊢; linarith
      have hm := Submodule.mul_mem_mul (ih q.2 h2) (hP q.1)
      rw [mul_assoc] at hm
      rw [mul_comm (P.coeff q.1)]
      have hle : N (((c + 1) * d : ℕ) : ℝ) * N (d : ℝ) ≤ N (((c + 1 + 1) * d : ℕ) : ℝ) :=
        (hNN _ _).trans (hN (le_of_eq (by push_cast; ring)))
      have hle' : 𝔅 * (N (((c + 1) * d : ℕ) : ℝ) * N (d : ℝ)) ≤ 𝔅 * N (((c + 1 + 1) * d : ℕ) : ℝ) :=
        mul_le_mul' le_rfl hle
      exact hle' hm

private lemma w792504 (w727006 : w575420) (m d e : ℕ)
    (he : e ≤ v538031 (m + 2) 1 (4 * (m + 1) * d)) :
    e + 4 * (m + 1) * d + 1 ≤ v538031 (m + 2) 2 d := by
  obtain ⟨hF, -, hG⟩ := w727006 (m + 2)
  obtain ⟨w571671, -, hsum, -⟩ := hG _ hF
  unfold v538031 at he ⊢
  rw [pow_one] at he
  rw [show (9 : ℕ) ^ 2 = 81 by norm_num]
  set F := w522146 (m + 2)
  set k := 4 * (m + 1) * d
  have h1 : k ≤ F^[9] k := w571671 0 9 k k (by norm_num) le_rfl
  have h2 := (hsum 9 k e k he h1).1
  have h3 : k ≤ F^[1] d := by
    change k ≤ w522146 (m + 2) d
    unfold w522146
    have hsq : 4 * (m + 1) * d ≤ (m + 2 + d + 2) ^ 2 := by
      zify; nlinarith [sq_nonneg ((m : ℤ) + 1 - d)]
    refine hsq.trans (Nat.pow_le_pow_right (by omega) ?_)
    nlinarith
  have h4 : F^[9 + 1] k ≤ F^[10] (F^[1] d) := w571671 _ 10 _ _ (by norm_num) h3
  rw [← Function.iterate_add_apply] at h4
  have h5 : F^[10 + 1] d ≤ F^[81] d := w571671 _ 81 d d (by norm_num) le_rfl
  have w911673 : e + k + 1 ≤ 1000 * (e + k + e * k + 1) := by nlinarith
  calc e + k + 1 ≤ 1000 * (e + k + e * k + 1) := w911673
    _ ≤ F^[9 + 1] k := h2
    _ ≤ F^[10 + 1] d := h4
    _ ≤ F^[81] d := h5

private lemma w663504 {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (N : ℝ → Submodule K S) (h1 : (1 : S) ∈ N 0)
    (hmul : ∀ a b y z, y ∈ N a → z ∈ N b → y * z ∈ N (a + b)) {y : S} {a : ℝ} (hy : y ∈ N a) :
    ∀ n : ℕ, y ^ n ∈ N (n * a) := by
  intro n
  induction n with
  | zero => simpa using h1
  | succ n ih =>
    rw [pow_succ]
    have := hmul _ _ _ _ ih hy
    convert this using 2
    push_cast
    ring

private lemma w359284 {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (N : ℝ → Submodule K S) (hmul : ∀ a b y z, y ∈ N a → z ∈ N b → y * z ∈ N (a + b))
    (𝔅 : Submodule K S) {u v : ℝ} {a X : S} (ha : a ∈ N u) (hX : X ∈ 𝔅 * N v) :
    a * X ∈ 𝔅 * N (v + u) := by
  rw [mul_comm a X]
  have h1 : X * a ∈ 𝔅 * N v * N u := Submodule.mul_mem_mul hX ha
  rw [mul_assoc] at h1
  have hle : N v * N u ≤ N (v + u) := Submodule.mul_le.2 fun y hy z hz => hmul _ _ _ _ hy hz
  have hle' : 𝔅 * (N v * N u) ≤ 𝔅 * N (v + u) :=
    Submodule.mul_le.2 fun b hb w hw => Submodule.mul_mem_mul hb (hle hw)
  exact hle' h1

theorem w741628 : w934357 := by
  intro span w727006 elim m d
  obtain ⟨e, he, H⟩ := elim (m + 2) 1 (m + 1) (4 * (m + 1) * d) (by omega) (by omega)
  have hG := w792504 w727006 m d e he
  refine ⟨e, by dsimp only; omega, ?_⟩
  intro p _ hp K S ι _ _ _ _ _ _ _ Q x 𝔅 l t hQ w795580 w800715
  dsimp only at hp ⊢
  classical
  obtain ⟨b₀, hb₀, hmax⟩ := Q.support.exists_max_image
    (fun b => Finsupp.weight (w313714 (p := p) l) b)
    (Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hQ))
  have w527694 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.mpr (Nat.Prime.pos Fact.out)) m
  obtain ⟨α, w283081⟩ : ∃ α, α = w063973 l b₀ := ⟨_, rfl⟩
  have w007650 : Finsupp.weight (w313714 (p := p) l) α =
      Finsupp.weight (w313714 (p := p) l) b₀ := by
    have h := w517108 l b₀
    rw [← w283081] at h
    conv_rhs => rw [← h]
    suffices h0 : Finsupp.weight (w313714 (p := p) l)
        (Finsupp.mapDomain (w520191 l) (v625225 l b₀)) = 0 by
      rw [map_add, h0, zero_add]
    rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (fun _ => by simp)
      (fun _ _ _ => by rw [add_smul])]
    refine Finset.sum_eq_zero fun v _ => ?_
    simp [w313714, w520191]
  have hα : ∀ b ∈ Q.support, Finsupp.weight (w313714 (p := p) l) b ≤
      Finsupp.weight (w313714 (p := p) l) α := fun b hb => w007650 ▸ hmax b hb
  have w237843 : ∀ v : v973332 (fun _ : ι => m + 1), v.1.1 = l → α v = 0 := by
    intro v w573381
    simp [w283081, w063973, w573381]
  obtain ⟨f, w388461⟩ : ∃ f, f = w603841 l α Q := ⟨_, rfl⟩
  have hf : f ≠ 0 := by rw [w388461, w283081]; exact w387893 l Q hb₀
  have w653453 : ∀ a ∈ f.support, w731930 p a 0 ≤ d * p ^ m := w388461 ▸ w822682 l α Q w795580
  have w547617 : ∀ a ∈ f.support, v957260 p (1 : Fin 1 → ℝ) a ≤ d := by
    intro a ha
    rw [w579700.w723958, Fin.sum_univ_one, div_le_iff₀ w527694]
    exact_mod_cast w653453 a ha
  have w637631 : ∀ n : ℕ, f ^ n ∈ w271546 p (fun _ : Fin 1 => m + 1) K 1 (n * d : ℕ) := by
    intro n
    induction n with
    | zero =>
      refine w606670.2 fun a ha => ?_
      rw [pow_zero, support_one, Finset.mem_singleton] at ha
      subst ha
      simp [v957260]
    | succ n ih =>
      rw [pow_succ]
      have := w294710 ih (w606670.2 w547617)
      convert this using 2
      push_cast
      ring
  have hep : e < p := by omega
  obtain ⟨M, J, A, h, w767044, w768426, w640775, w817069⟩ := H p hep K (f ^ (4 * (m + 1))) (pow_ne_zero _ hf)
    (by simpa [mul_assoc] using w637631 (4 * (m + 1)))
  obtain ⟨y, w198322⟩ : ∃ y : w300491 p (Fin 1) S, y = fun _ => x l := ⟨_, rfl⟩
  obtain ⟨z, w080598⟩ : ∃ z : S, z = (x l).coeff 0 ^ p ^ m := ⟨_, rfl⟩
  obtain ⟨w684205, w722820, w824631, w441750, -, -, -, w163461⟩ := span p K (m + 1) (Fin 1) S y
  obtain ⟨-, -, -, w368691, -, -, -, w525129⟩ := span p K (m + 1) ι S x
  obtain ⟨w504903, w166442⟩ : ∃ w504903 : Unit → WittVector p S,
      w504903 = fun _ => WittVector.teichmuller p ((x l).coeff 0) := ⟨_, rfl⟩
  obtain ⟨w371217, w857782, w991609, w614408, -, -, -, -⟩ := span p K (m + 1) Unit S w504903
  have hYX : ∀ k : ℝ, w714333 p K (m + 1) y k ≤ w714333 p K (m + 1) x k := by
    intro k
    have := w525129 (Fin 1) y 1 k (fun _ => by simpa [w198322] using w368691 l)
    simpa using this
  have hTY : ∀ k : ℝ, w714333 p K (m + 1) w504903 k ≤ w714333 p K (m + 1) y k := by
    intro k
    have := w163461 Unit w504903 1 k (fun _ j hj => by
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp only [w166442, WittVector.teichmuller_coeff_zero]
        simpa [w198322] using w441750 0 0 (Nat.succ_pos m)
      · simp only [w166442, WittVector.teichmuller_coeff_pos _ _ _ hj0]
        exact Submodule.zero_mem _)
    simpa using this
  have w650175 : ∀ k : ℕ, z ^ k ∈ w714333 p K (m + 1) w504903 k := by
    intro k
    have h0 := w614408 () 0 (Nat.succ_pos m)
    have e0 : (w504903 ()).coeff 0 = (x l).coeff 0 := by rw [w166442, WittVector.teichmuller_coeff_zero]
    rw [e0] at h0
    have := w663504 _ w857782 w991609 h0 (p ^ m * k)
    rw [w080598, ← pow_mul]
    convert this using 2
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.Prime.ne_zero Fact.out)
    push_cast
    field_simp
    ring
  obtain ⟨P, w799076⟩ : ∃ P, P = shift p m y f := ⟨_, rfl⟩
  have hPc : ∀ I, P.coeff I = ev K _ y (D p K I f) :=
      fun I => w799076 ▸ w579700.w307439 y f I
  have hPN : ∀ I, P.coeff I ∈ w714333 p K (m + 1) y (d : ℕ) := by
    intro I
    rw [hPc]
    refine Submodule.mem_map.2 ⟨D p K I f, w606670.2 fun a ha => ?_, rfl⟩
    obtain ⟨b, hb, hbt⟩ := w166669 ha
    have h1 := w653453 b hb
    have h2 : w731930 p a 0 ≤ w731930 p b 0 := by rw [hbt, Pi.add_apply]; exact Nat.le_add_right _ _
    rw [w579700.w723958, Fin.sum_univ_one, div_le_iff₀ w527694]
    exact_mod_cast h2.trans h1
  have w982678 : ∀ I, v957260 p (1 : Fin 1 → ℝ) I ≤ 1 → P.coeff I ∈ 𝔅 := by
    intro I hI
    rw [hPc, w198322, w388461, w000098 l x Q α hα w237843 I, ← w579700.w307439]
    refine w800715 _ ?_
    have := w210084 (p := p) l I b₀ (w795580 b₀ hb₀)
    rw [← w283081] at this
    push_cast at this ⊢
    linarith
  have w462571 := w990949 _ w684205 w722820 w824631 𝔅 d P hPN w982678 (4 * m + 3)
  have h4 : 4 * m + 3 + 1 = 4 * (m + 1) := by ring
  rw [h4] at w462571
  have w688312 : ev K (fun _ : Fin 1 => m + 1) y (w199037 p _ K h) = aeval (fun _ : Fin 1 => z) h := by
    simp only [w199037]
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    refine congrArg (fun g => aeval g h) (funext fun i => ?_)
    rw [Nat.add_sub_cancel, map_pow, w080598]
    congr 1
    have hu := w579700.w588342 (p := p) (m := m) (S := K)
      (⟨(i, 0), Nat.succ_pos m⟩ : v973332 fun _ : Fin 1 => m + 1)
    simp only at hu
    rw [hu]
    simp only [ev, w198322]
    exact aeval_X _ _
  have w387121 : aeval (fun _ : Fin 1 => z) h ∈ 𝔅 * w714333 p K (m + 1) y
      ((4 * (m + 1) * d : ℕ) + e) := by
    rw [← w688312, w640775, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_mul]
    have hA : ev K _ y (A i) ∈ w714333 p K (m + 1) y e := Submodule.mem_map.2 ⟨A i, (w817069 i).2, rfl⟩
    have hD : ev K _ y (D p K (J i) (f ^ (4 * (m + 1)))) = (P ^ (4 * (m + 1))).coeff (J i) := by
      rw [← w579700.w307439, w799076, w388461, shift, shift, map_pow]
    rw [hD]
    have w513829 := (w817069 i).1
    have := w359284 _ w824631 𝔅 hA (w462571 (J i) (by push_cast at w513829 ⊢; linarith))
    simpa [mul_assoc] using this
  obtain ⟨s₀, hs₀, w159613⟩ := h.support.exists_min_image (fun s => s 0)
    (Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp w767044))
  have hc₀ : h.coeff s₀ ≠ 0 := mem_support_iff.mp hs₀
  have hsum : ∀ s : Fin 1 →₀ ℕ, (s.sum fun _ n => n) = s 0 := by
    intro s
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_one]
  have hle : ∀ s ∈ h.support, s 0 ≤ e := by
    intro s hs
    have := le_totalDegree hs
    rw [hsum] at this
    omega
  have w728137 : ∀ s : Fin 1 →₀ ℕ, (s.prod fun _ k => z ^ k) = z ^ s 0 := by
    intro s
    rw [Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_one]
  have hgt : ∀ s ∈ h.support.erase s₀, s₀ 0 + 1 ≤ s 0 := by
    intro s hs
    obtain ⟨w713276, hs⟩ := Finset.mem_erase.mp hs
    have h1 := w159613 s hs
    have h2 : s 0 ≠ s₀ 0 := fun heq =>
      w713276 (Finsupp.ext fun i => by rw [Subsingleton.elim i 0]; exact heq)
    omega
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : S,
      w₀ = ∑ s ∈ h.support.erase s₀, h.coeff s • z ^ (s 0 - s₀ 0 - 1) := ⟨_, rfl⟩
  have hH : aeval (fun _ : Fin 1 => z) h = h.coeff s₀ • z ^ s₀ 0 + z ^ (s₀ 0 + 1) * w₀ := by
    conv_lhs => rw [h.as_sum]
    rw [map_sum, ← Finset.add_sum_erase _ _ hs₀, hw₀, Finset.mul_sum]
    congr 1
    · rw [aeval_monomial, w728137, Algebra.smul_def]
    · refine Finset.sum_congr rfl fun s hs => ?_
      rw [aeval_monomial, w728137, Algebra.smul_def, mul_left_comm, ← pow_add]
      have := hgt s hs
      rw [show s₀ 0 + 1 + (s 0 - s₀ 0 - 1) = s 0 by omega]
  have w380468 : w₀ ∈ w714333 p K (m + 1) w504903 e := by
    rw [hw₀]
    refine Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ (w371217 ?_ (w650175 _))
    have h2 := hle s (Finset.mem_of_mem_erase hs)
    exact_mod_cast (by omega : s 0 - s₀ 0 - 1 ≤ e)
  have w175565 : ∀ a b : ℝ, a ≤ b →
      𝔅 * w714333 p K (m + 1) y a ≤ 𝔅 * w714333 p K (m + 1) y b := fun a b hab =>
    Submodule.mul_le.2 fun u hu w hw => Submodule.mul_mem_mul hu (w684205 hab hw)
  have w062250 : ∀ n : ℕ, ∃ q ∈ w714333 p K (m + 1) w504903 (n * e : ℕ),
      ∃ β ∈ 𝔅 * w714333 p K (m + 1) y (((4 * (m + 1) * d : ℕ) + e) + n * (e + 1) : ℝ),
        z ^ e = z ^ (e + n) * q + β := by
    intro n
    induction n with
    | zero => exact ⟨1, by simpa using w857782, 0, Submodule.zero_mem _, by simp⟩
    | succ n ih =>
      obtain ⟨q, hq, β, hβ, w904699⟩ := ih
      obtain ⟨k, hk⟩ : ∃ k, k = e + n - s₀ 0 := ⟨_, rfl⟩
      have w333242 := hle s₀ hs₀
      have w578897 : z ^ (e + n) = z ^ k * z ^ s₀ 0 := by rw [← pow_add]; congr 1; omega
      have w053627 : z ^ (e + (n + 1)) = z ^ k * z ^ (s₀ 0 + 1) := by rw [← pow_add]; congr 1; omega
      refine ⟨-((h.coeff s₀)⁻¹ • (w₀ * q)), ?_,
        β + (h.coeff s₀)⁻¹ • (z ^ k * q * aeval (fun _ : Fin 1 => z) h), ?_, ?_⟩
      · refine Submodule.neg_mem _ (Submodule.smul_mem _ _ ?_)
        refine w371217 ?_ (w991609 _ _ _ _ w380468 hq)
        push_cast
        exact le_of_eq (by ring)
      · have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
        refine Submodule.add_mem _ (w175565 _ _ ?_ hβ) (Submodule.smul_mem _ _ ?_)
        · push_cast
          linarith
        · have w579332 : z ^ k * q ∈ w714333 p K (m + 1) y ((k : ℝ) + (n * e : ℕ)) :=
            w824631 _ _ _ _ (hTY _ (w650175 k)) (hTY _ hq)
          refine w175565 _ _ ?_ (w359284 _ w824631 𝔅 w579332 w387121)
          have hk' : (k : ℝ) ≤ e + n := by exact_mod_cast (by omega : k ≤ e + n)
          have w143865 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          push_cast at hk' ⊢
          linarith
      · rw [w904699, w578897, w053627, hH]
        have hai : algebraMap K S (h.coeff s₀)⁻¹ * algebraMap K S (h.coeff s₀) = 1 := by
          rw [← map_mul, inv_mul_cancel₀ hc₀, map_one]
        simp only [Algebra.smul_def]
        linear_combination (-(z ^ k * z ^ s₀ 0 * q)) * hai
  obtain ⟨q, hq, β, hβ, w904699⟩ := w062250 t
  have hxz : ∀ n : ℕ, (x l).coeff 0 ^ (n * p ^ m) = z ^ n := fun n => by
    rw [w080598, ← pow_mul, mul_comm]
  rw [hxz, hxz, w904699]
  obtain ⟨G, w415612⟩ : ∃ G, G = v538031 (m + 2) 2 d := ⟨_, rfl⟩
  rw [← w415612] at hG ⊢
  have hN : 4 * (m + 1) * d + e + t * (e + 1) ≤ G * (t + 1) := by
    have := Nat.mul_le_mul_left t (show e + 1 ≤ G by omega)
    nlinarith
  have hN' : t * e ≤ G * (t + 1) := by
    have := Nat.mul_le_mul_left t (show e ≤ G by omega)
    nlinarith
  refine Submodule.add_mem_sup (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) ?_) ?_
  · have := w371217 (show ((t * e : ℕ) : ℝ) ≤ ((G * (t + 1) : ℕ) : ℝ) from
      by exact_mod_cast hN') hq
    rwa [w166442] at this
  · refine (Submodule.mul_le.2 fun u hu w hw => Submodule.mul_mem_mul hu (hYX _ (w684205 ?_ hw))) hβ
    have hR : ((4 * (m + 1) * d + e + t * (e + 1) : ℕ) : ℝ) ≤ ((G * (t + 1) : ℕ) : ℝ) := by
      exact_mod_cast hN
    push_cast at hR ⊢
    linarith

end w439130.w078010

end

namespace w439130.w078010

theorem w540297 : w196196 := by
  intro K S φ _ _ _ 𝒪 𝓡 𝓕 len G h1 hG hlast
  refine ⟨fun a => Submodule.span K (⋃ b < a, G b), by simp, fun a ha => ⟨?_, fun f => ?_⟩, hlast⟩
  · rw [Submodule.span_le, Set.iUnion₂_subset_iff]
    intro b hb y hy
    exact (hG b (by omega) y hy).1
  · rw [Submodule.span_le, Set.iUnion₂_subset_iff]
    intro b hb y hy
    rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb | rfl
    · have w567796 : y ∈ Submodule.span K (⋃ b < a, G b) :=
        Submodule.subset_span (Set.mem_iUnion₂.mpr ⟨b, hb, hy⟩)
      have hmul := Submodule.mul_mem_mul (Submodule.mem_sup_left w567796 : y ∈ _ ⊔ 𝓡) h1
      rw [mul_one] at hmul
      exact Submodule.mem_sup_right hmul
    · exact (hG b ha y hy).2 f

end w439130.w078010

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893
open w439130.w966260.v542217 (w007973 w717044)

namespace w520516

private theorem w746071 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {t t' : ℝ}
    (h : t' ≤ t) :
    w360719 p dep K 1 t ≤ w360719 p dep K 1 t' :=
  restrictSupport_mono K fun _ ha => le_trans h ha

private theorem w460773 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {k k' : ℝ}
    (h : k ≤ k') :
    w271546 p dep K 1 k ≤ w271546 p dep K 1 k' :=
  restrictSupport_mono K fun _ ha => le_trans ha h

private theorem w965670 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    {ι κ : Type}
    {t t' : ℝ} {k k' : ℕ} (ht : t' ≤ t) (hk : k ≤ k') (r : w300491 p κ (w007973 K n ι)) :
    w717044 p K n t k r ≤ w717044 p K n t' k' r :=
  Submodule.map_mono (inf_le_inf (w746071 ht) (w460773 (by exact_mod_cast hk)))

end w520516

open w520516 in
theorem w267066 : w520516 := by
  intro p _ m K σ ν _ _ _ _ ρ θ θ' k k' Q hθ hk ⟨E, hE, hQ⟩
  exact ⟨E, hE.trans hk, mul_le_mul' (w965670 p K (m + 1) (by exact_mod_cast hθ) hk _)
    (w460773 (by exact_mod_cast hk)) hQ⟩

end w439130.w078010

end

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492

theorem w820266 : w867281 := by
  intro p _ m K S ι _ _ _ _ _ x Q
  show ev K _ _ Q = ev K _ _ Q
  have h : (fun l => WittVector.map (C : S →+* v129527 S fun _ : ι => m + 1) (x l) +
      ∑ k, WittVector.map C ((1 : Matrix ι ι (WittVector p S)) l k) * w317477 p
          (fun _ : ι => m + 1) S k) =
      w300491.map (C : S →+* v129527 S fun _ : ι => m + 1) x + w317477 p _ S := by
    funext l
    simp only [Matrix.one_apply, apply_ite (WittVector.map _), map_one, map_zero, ite_mul, one_mul,
        zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Pi.add_apply]
    rfl
  exact congrArg (fun y => ev K _ y Q) h

end w439130.w078010

end

namespace w439130.w078010
open w439130.V w439130.V.v817492 w439130.V.w618655 w439130.v274497

namespace w732270

private noncomputable def v008273 (d : ℕ) : v963597 (Fin d) 0 :=
  v963597.mk Empty Empty.elim d (Function.Embedding.refl _) (fun _ => 0) Fin.elim0

private theorem w622752 (d : ℕ) (i : Fin d) :
    i ∈ Finset.map (v008273 d).e Finset.univ := by
  simp only [v008273, Finset.mem_map]
  exact ⟨i, Finset.mem_univ i, rfl⟩

private theorem w833018 (d : ℕ) : (v008273 d).v074912 0 := by
  refine ⟨(Fintype.card_eq_zero : Fintype.card Empty = 0).le, fun _ => ?_, fun i => Fin.elim0 i⟩
  simp [v008273, v992012]

private theorem w927319 (k : Type) [Field k] [NumberField k] (c : Empty → k) :
    v319926 c = 1 := by
  simp [v319926]

private theorem w869331 (k : Type) [Field k] (d : ℕ) (c : (v008273 d).γ → k)
    (a : Fin d → k) : w960950 (v008273 d) c a := by
  refine ⟨fun i hi => absurd (w622752 d i) hi, fun v w573381 _ => funext fun l => w573381 l (w622752 d l)⟩

end w732270

open w732270 in
theorem w974508 : w732270 := fun k _ _ d =>
  ⟨v008273 d, Empty.elim, rfl, w833018 d, w927319 k _, w869331 k d _⟩

end w439130.w078010
