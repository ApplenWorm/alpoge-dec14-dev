import Mathlib
import P.M34731
import P.M35742

set_option autoImplicit false
noncomputable section
namespace w581521.w167885
open w581521.w933418 w128585

section w780192
variable {R X : Type} [CommRing R] [MulAction ℂˣ X] (ev : X → R →+* ℂ)

def w422588 (j : ℕ) (f : R) : Prop := ∀ (s : ℂˣ) (x : X), ev (s • x) f = s.1 ^ j * ev x f

variable {ev}
theorem w484189 (j : ℕ) : w422588 ev j (0 : R) := fun s x => by simp
theorem w610035 {j : ℕ} {f g : R} (hf : w422588 ev j f) (hg : w422588 ev j g) : w422588 ev j (f + g) :=
  fun s x => by rw [map_add, map_add, hf, hg]; ring
theorem w062769 {j : ℕ} {f : R} (hf : w422588 ev j f) : w422588 ev j (-f) :=
  fun s x => by rw [map_neg, map_neg, hf]; ring
theorem w656992 {j k : ℕ} {f g : R} (hf : w422588 ev j f) (hg : w422588 ev k g) : w422588 ev (j + k) (f * g) :=
  fun s x => by rw [map_mul, map_mul, hf, hg]; ring
theorem w088159 : w422588 ev 0 (1 : R) := fun s x => by simp
theorem w438648 {j : ℕ} {f : R} (hf : w422588 ev j f) (n : ℕ) : w422588 ev (j * n) (f ^ n) :=
  fun s x => by rw [map_pow, map_pow, hf, mul_pow, ← pow_mul]

theorem w924087 (P : Polynomial ℂ) (h : ∀ s : ℂ, s ≠ 0 → P.eval s = 0) : P = 0 :=
  P.eq_zero_of_infinite_isRoot ((Set.finite_singleton (0 : ℂ)).infinite_compl.mono fun s hs => h s hs)

variable (hind : ∀ g : R, (∀ x, ev x g = 0) → g = 0)
include hind

theorem w542171 {α : Type} (S : Finset α) (deg : α → ℕ) (u : α → R) (hu : ∀ t ∈ S, w422588 ev (deg t) (u t))
    (h0 : ∑ t ∈ S, u t = 0) (e : ℕ) : ∑ t ∈ S, (if deg t = e then u t else 0) = 0 := by
  classical
  apply hind; intro x
  have hP := w924087 (∑ t ∈ S, Polynomial.C (ev x (u t)) * Polynomial.X ^ deg t) (fun s hs => by
    have h1 := congrArg (ev (Units.mk0 s hs • x)) h0
    rw [map_sum, map_zero] at h1
    rw [← h1, Polynomial.eval_finset_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [hu t ht, Units.val_mk0]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]; ring)
  have h2 := congrArg (fun P => Polynomial.coeff P e) hP
  simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at h2
  rw [map_sum, ← h2]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h : deg t = e
  · simp [h]
  · rw [if_neg h, if_neg (fun h' : e = deg t => h h'.symm), map_zero]

theorem w569266 (a : ℕ →₀ R) (ha : ∀ d, w422588 ev d (a d)) {j : ℕ} (hf : w422588 ev j (a.sum fun _ v => v)) :
    ∀ e, e ≠ j → a e = 0 := by
  classical
  intro e he
  have h := w542171 hind (Finset.insertNone a.support) (fun o => o.elim j id)
    (fun o => o.elim (-(a.sum fun _ v => v)) (fun d => a d)) ?_ ?_ e
  · rw [Finset.sum_insertNone] at h
    change (if j = e then -(a.sum fun _ v => v) else 0) + ∑ d ∈ a.support, (if d = e then a d else 0) = 0 at h
    rw [if_neg (Ne.symm he), zero_add, Finset.sum_ite_eq'] at h
    split_ifs at h with h'
    · exact h
    · exact Finsupp.notMem_support_iff.1 h'
  · intro t _
    cases t with
    | none => exact w062769 hf
    | some d => exact ha d
  · rw [Finset.sum_insertNone]; simp only [Option.elim_none, Option.elim_some, Finsupp.sum]; ring

theorem w479454 (a : ℕ →₀ R) (ha : ∀ d, w422588 ev d (a d)) {j : ℕ} (hf : w422588 ev j (a.sum fun _ v => v)) :
    (a.sum fun _ v => v) = a j :=
  Finsupp.sum_eq_single j (fun d _ hd => w569266 hind a ha hf d hd) (fun _ => rfl)

theorem w822447 [IsDomain R] (hgr : ∀ f : R, ∃ (N : ℕ) (g : ℕ → R), (∀ j, w422588 ev j (g j)) ∧ f = ∑ j ∈ Finset.range N, g j)
    {r g' : R} {j' E : ℕ} (hg : w422588 ev j' g') (w713276 : g' ≠ 0) (w840286 : w422588 ev (E + j') (r * g')) : w422588 ev E r := by
  classical
  obtain ⟨N, h, hh, rfl⟩ := hgr r
  have hk : ∀ k ∈ Finset.range N, k ≠ E → h k = 0 := by
    intro k hk w029414
    have hs := w542171 hind (Finset.insertNone (Finset.range N)) (fun o => o.elim (E + j') (fun k => k + j'))
      (fun o => o.elim (-((∑ k ∈ Finset.range N, h k) * g')) (fun k => h k * g')) ?_ ?_ (k + j')
    · rw [Finset.sum_insertNone] at hs
      simp only [Option.elim_none, Option.elim_some, add_left_inj] at hs
      simp only [Ne.symm w029414, if_false, zero_add, Finset.sum_ite_eq', hk, if_true] at hs
      exact (mul_eq_zero.1 hs).resolve_right w713276
    · intro t _
      cases t with
      | none => exact w062769 w840286
      | some k' => exact w656992 (hh k') hg
    · rw [Finset.sum_insertNone]; simp only [Option.elim_none, Option.elim_some]; rw [Finset.sum_mul]; ring
  have : ∑ k ∈ Finset.range N, h k = ∑ k ∈ Finset.range N, (if k = E then h k else 0) :=
    Finset.sum_congr rfl fun k hk' => by
      split_ifs with h1
      · rfl
      · exact hk k hk' h1
  rw [this, Finset.sum_ite_eq']
  split_ifs
  · exact hh E
  · exact w484189 E

end w780192

theorem w299295 {R : Type} [CommRing R] (G : ℕ → AddSubgroup R)
    (hmul : ∀ d e x y, x ∈ G d → y ∈ G e → x * y ∈ G (d + e)) (h1 : (1 : R) ∈ G 0) {s : Set R}
    (hs : ∀ x ∈ s, ∃ d, x ∈ G d) {x : R} (hx : x ∈ Subring.closure s) :
    ∃ a : ℕ →₀ R, (∀ d, a d ∈ G d) ∧ (a.sum fun _ v => v) = x := by
  classical
  induction hx using Subring.closure_induction with
  | mem x hx =>
    obtain ⟨d, hd⟩ := hs x hx
    refine ⟨Finsupp.single d x, fun e => ?_, Finsupp.sum_single_index rfl⟩
    rw [Finsupp.single_apply]; split_ifs with h
    · exact h ▸ hd
    · exact zero_mem _
  | zero => exact ⟨0, fun _ => zero_mem _, Finsupp.sum_zero_index⟩
  | one =>
    refine ⟨Finsupp.single 0 1, fun e => ?_, Finsupp.sum_single_index rfl⟩
    rw [Finsupp.single_apply]; split_ifs with h
    · exact h ▸ h1
    · exact zero_mem _
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨a + b, fun d => add_mem (ha d) (hb d), Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)⟩
  | neg x _ hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    refine ⟨-a, fun d => neg_mem (ha d), ?_⟩
    rw [Finsupp.sum_neg_index (fun _ => rfl)]; simp [Finsupp.sum]
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
    refine ⟨∑ d ∈ a.support, ∑ e ∈ b.support, Finsupp.single (d + e) (a d * b e), fun n => ?_, ?_⟩
    · rw [Finsupp.finsetSum_apply]; refine sum_mem fun d _ => ?_
      rw [Finsupp.finsetSum_apply]; refine sum_mem fun e _ => ?_
      rw [Finsupp.single_apply]; split_ifs with h
      · exact h ▸ hmul d e _ _ (ha d) (hb e)
      · exact zero_mem _
    · have key : ∀ (s : Finset ℕ) (g : ℕ → ℕ →₀ R), (∑ i ∈ s, g i).sum (fun _ v => v) = ∑ i ∈ s, (g i).sum (fun _ v => v) :=
        fun s g => (Finsupp.sum_finsetSum_index (fun _ => rfl) (fun _ _ _ => rfl)).symm
      rw [key]
      refine (Finset.sum_congr rfl fun d _ => ?_).trans (Finset.sum_mul_sum _ _ _ _).symm
      rw [key]
      exact Finset.sum_congr rfl fun e _ => Finsupp.sum_single_index rfl

section w532874
variable {R X Ω F : Type} [CommRing R] [IsDomain R] [MulAction ℂˣ X] {ev : X → R →+* ℂ} [Field Ω] [Algebra R Ω]
  [IsFractionRing R Ω] [Field F] {Φ : F →+* Ω} {A : Subring R} {w381933 : Subring F} {z : R}

theorem w218035 {S B : Type} [CommRing S] [CommRing B] (φ : S →+* B) (n : ℕ) (c : ℕ → S) (x : B) :
    (Polynomial.X ^ n + ∑ k : Fin n, Polynomial.C (c k) * Polynomial.X ^ (k : ℕ)).eval₂ φ x =
      x ^ n + ∑ k ∈ Finset.range n, φ (c k) * x ^ k := by
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul,
    Polynomial.eval₂_C]
  rw [Fin.sum_univ_eq_sum_range (fun k => φ (c k) * x ^ k) n]

theorem w450472 {S : Type} [CommRing S] (n : ℕ) (c : ℕ → S) :
    (Polynomial.X ^ n + ∑ k : Fin n, Polynomial.C (c k) * Polynomial.X ^ (k : ℕ)).Monic :=
  Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

theorem w819669 (hind : ∀ g : R, (∀ x, ev x g = 0) → g = 0) (hΦ : Function.Injective Φ)
    (hz : algebraMap R Ω z ≠ 0)
    (h1f : ∀ a ∈ w381933, ∃ j, ∃ f ∈ A, w422588 ev j f ∧ Φ a * algebraMap R Ω z ^ j = algebraMap R Ω f)
    (w554030 : ∀ f ∈ A, ∃ b : ℕ →₀ R, (∀ d, w422588 ev d (b d) ∧ ∃ w ∈ w381933, Φ w * algebraMap R Ω z ^ d = algebraMap R Ω (b d)) ∧
      (b.sum fun _ v => v) = f) (a : F) :
    a ∈ w381933 ↔ ∃ j, ∃ f ∈ A, w422588 ev j f ∧ Φ a * algebraMap R Ω z ^ j = algebraMap R Ω f := by
  refine ⟨h1f a, fun ⟨j, f, hfA, hfd, hfe⟩ => ?_⟩
  obtain ⟨b, hb, rfl⟩ := w554030 f hfA
  rw [w479454 hind b (fun d => (hb d).1) hfd] at hfe
  obtain ⟨w, hw, hwe⟩ := (hb j).2
  have : Φ w = Φ a := mul_right_cancel₀ (pow_ne_zero j hz) (hwe.trans hfe.symm)
  exact hΦ this ▸ hw

theorem w230126 [IsIntegrallyClosed R] (hind : ∀ g : R, (∀ x, ev x g = 0) → g = 0)
    (hgr : ∀ f : R, ∃ (N : ℕ) (g : ℕ → R), (∀ j, w422588 ev j (g j)) ∧ f = ∑ j ∈ Finset.range N, g j)
    (hz : algebraMap R Ω z ≠ 0) (w338755 : z ∈ A) (w775185 : w422588 ev 1 z)
    (hr : ∀ a, ∃ j f g, w422588 ev j f ∧ w422588 ev j g ∧ Φ a = algebraMap R Ω f / algebraMap R Ω g)
    (h1f : ∀ a ∈ w381933, ∃ j, ∃ f ∈ A, w422588 ev j f ∧ Φ a * algebraMap R Ω z ^ j = algebraMap R Ω f)
    {a : F} (ha : IsIntegral w381933 a) :
    ∃ j f, IsIntegral A f ∧ w422588 ev j f ∧ Φ a * algebraMap R Ω z ^ j = algebraMap R Ω f := by
  classical
  obtain ⟨p, hp, hpa⟩ := ha
  set n := p.natDegree with hn
  choose e g hgA hgd w112245 using fun k => h1f (p.coeff k).1 (p.coeff k).2
  set E := ∑ k ∈ Finset.range (n + 1), e k with w730890
  have hE : ∀ k, k < n + 1 → e k ≤ E := fun k hk =>
    Finset.single_le_sum (f := e) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hk)
  set g' : ℕ → R := fun k => g k * z ^ (E * (n - k) - e k) with hg'
  have w911434 : ∀ k, g' k ∈ A := fun k => mul_mem (hgA k) (pow_mem w338755 _)
  have w521226 : ∀ k, k < n → Φ (p.coeff k).1 * algebraMap R Ω z ^ (E * (n - k)) = algebraMap R Ω (g' k) := by
    intro k hk
    have h1 : e k ≤ E * (n - k) := (hE k (by omega)).trans (Nat.le_mul_of_pos_right E (by omega))
    rw [hg', map_mul, map_pow, ← w112245 k, mul_assoc, ← pow_add, Nat.add_sub_cancel' h1]
  have w000881 : Φ (Polynomial.eval₂ (algebraMap w381933 F) a p) = 0 := by rw [hpa, map_zero]
  rw [Polynomial.eval₂_eq_sum_range, map_sum, Finset.sum_range_succ, ← hn] at w000881
  have w789970 : ∀ x : w381933, algebraMap w381933 F x = x.1 := fun _ => rfl
  simp only [w789970, map_mul, map_pow] at w000881
  set c := Φ a * algebraMap R Ω z ^ E with hc
  have hce : c ^ n + ∑ k ∈ Finset.range n, algebraMap R Ω (g' k) * c ^ k = 0 := by
    have h2 := congrArg (· * algebraMap R Ω z ^ (E * n)) w000881
    simp only [zero_mul, add_mul, Finset.sum_mul] at h2
    rw [← h2, add_comm (c ^ n)]
    congr 1
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.1 hk
      rw [← w521226 k hk']
      have h3 : E * n = E * (n - k) + E * k := by rw [← mul_add, Nat.sub_add_cancel hk'.le]
      rw [h3, pow_add, hc, mul_pow, ← pow_mul]; ring
    · rw [hp.coeff_natDegree, hc, mul_pow, ← pow_mul, mul_comm E n]; simp
  set w929975 : ℕ → A := fun k => ⟨g' k, w911434 k⟩ with w970366
  have hqc : (Polynomial.X ^ n + ∑ k : Fin n, Polynomial.C (w929975 k) * Polynomial.X ^ (k : ℕ)).eval₂
      ((algebraMap R Ω).comp (algebraMap A R)) c = 0 := by
    rw [w218035]; exact hce
  have hcR : IsIntegral R c := ⟨_, (w450472 n w929975).map (algebraMap A R), by rw [Polynomial.eval₂_map]; exact hqc⟩
  obtain ⟨r, hr'⟩ := (IsIntegrallyClosed.isIntegral_iff (R := R) (K := Ω)).1 hcR
  have w207605 : IsIntegral A r := ⟨_, w450472 n w929975, by
    apply IsFractionRing.injective R Ω
    rw [map_zero, Polynomial.hom_eval₂, hr']; exact hqc⟩
  refine ⟨E, r, w207605, ?_, hr'.symm⟩
  obtain ⟨j', f', g'', hf', w988809, hfg⟩ := hr a
  by_cases h0 : g'' = 0
  · have : r = 0 := by
      apply IsFractionRing.injective R Ω; rw [hr', map_zero, hc, hfg, h0]; simp
    rw [this]; exact w484189 E
  · apply w822447 hind hgr w988809 h0
    have w713276 : algebraMap R Ω g'' ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R Ω)).2 h0
    have : r * g'' = f' * z ^ E := IsFractionRing.injective R Ω (by
      rw [map_mul, map_mul, hr', map_pow, hc, hfg]; field_simp)
    have w332046 : w422588 ev E (z ^ E) := by have := w438648 w775185 E; rwa [one_mul] at this
    rw [this, add_comm]; exact w656992 hf' w332046

theorem w505767 (hind : ∀ g : R, (∀ x, ev x g = 0) → g = 0) (hΦ : Function.Injective Φ)
    (hz : algebraMap R Ω z ≠ 0)
    (w554030 : ∀ f ∈ A, ∃ b : ℕ →₀ R, (∀ d, w422588 ev d (b d) ∧ ∃ w ∈ w381933, Φ w * algebraMap R Ω z ^ d = algebraMap R Ω (b d)) ∧
      (b.sum fun _ v => v) = f)
    {a : F} {j : ℕ} {f : R} (hfA : IsIntegral A f) (hfd : w422588 ev j f) (hfe : Φ a * algebraMap R Ω z ^ j = algebraMap R Ω f) :
    IsIntegral w381933 a := by
  classical
  obtain ⟨p, hp, hpf⟩ := hfA
  set n := p.natDegree with hn
  choose b hb hbs using fun k => w554030 (p.coeff k).1 (p.coeff k).2
  have hsplit := w542171 hind ((Finset.range (n + 1)).sigma fun k => (b k).support) (fun t => t.2 + j * t.1)
    (fun t => b t.1 t.2 * f ^ t.1) (fun t _ => w656992 (hb t.1 t.2).1 (w438648 hfd t.1)) ?_ (j * n)
  · rw [Finset.sum_sigma] at hsplit
    have hH : ∑ k ∈ Finset.range (n + 1), b k (j * (n - k)) * f ^ k = 0 := by
      rw [← hsplit]; refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      have hjn : j * n = j * (n - k) + j * k := by rw [← mul_add, Nat.sub_add_cancel hk']
      rw [Finset.sum_eq_single (j * (n - k))]
      · rw [if_pos hjn.symm]
      · intro d _ hd; rw [if_neg]; intro h; exact hd (Nat.add_right_cancel (h.trans hjn))
      · intro hnot; rw [Finsupp.notMem_support_iff.1 hnot]; simp
    have h1 : ((b n).sum fun _ v => v) = 1 := by rw [hbs n, hn, hp.coeff_natDegree]; rfl
    have hn1 : b n 0 = 1 := (w479454 hind (b n) (fun d => (hb n d).1) (h1 ▸ w088159)).symm.trans h1
    choose w hw hwe using fun k => (hb k (j * (n - k))).2
    set w519884 : ℕ → w381933 := fun k => ⟨w k, hw k⟩ with w230147
    refine ⟨_, w450472 n w519884, ?_⟩
    apply hΦ
    rw [map_zero, w218035]
    have w815141 : algebraMap R Ω z ^ (j * n) ≠ 0 := pow_ne_zero _ hz
    apply mul_right_cancel₀ w815141
    have w789970 : ∀ x : w381933, algebraMap w381933 F x = x.1 := fun _ => rfl
    simp only [zero_mul, w789970, w230147, map_add, map_sum, map_mul, map_pow]
    rw [← map_zero (algebraMap R Ω), ← hH, Finset.sum_range_succ, map_add, map_sum, Nat.sub_self, mul_zero, hn1,
      one_mul, add_mul, Finset.sum_mul, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.1 hk
      rw [map_mul, map_pow, ← hwe k, ← hfe]
      have hjn : j * n = j * (n - k) + j * k := by rw [← mul_add, Nat.sub_add_cancel hk'.le]
      rw [hjn, pow_add, mul_pow, ← pow_mul]; ring
    · rw [map_pow, ← hfe, mul_pow, ← pow_mul]
  · rw [Finset.sum_sigma, Polynomial.eval₂_eq_sum_range] at *
    rw [← hpf]; refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only
    rw [← Finset.sum_mul]; congr 1; exact hbs k


def w085814 (ev : X → R →+* ℂ) (Φ : F →+* Ω) (A : Subring R) (z : R) (w338755 : z ∈ A) (w775185 : w422588 ev 1 z) : Subring F where
  carrier := {a | ∃ j, ∃ f ∈ A, w422588 ev j f ∧ Φ a * algebraMap R Ω z ^ j = algebraMap R Ω f}
  mul_mem' := by
    rintro a b ⟨j, f, hf, hd, he⟩ ⟨k, g, hg, hd', w681963⟩
    exact ⟨j + k, f * g, mul_mem hf hg, w656992 hd hd', by rw [map_mul, map_mul, pow_add, ← he, ← w681963]; ring⟩
  one_mem' := ⟨0, 1, one_mem _, w088159, by simp⟩
  add_mem' := by
    rintro a b ⟨j, f, hf, hd, he⟩ ⟨k, g, hg, hd', w681963⟩
    have w579332 : w422588 ev k (z ^ k) := by have := w438648 w775185 k; rwa [one_mul] at this
    have w004750 : w422588 ev j (z ^ j) := by have := w438648 w775185 j; rwa [one_mul] at this
    refine ⟨j + k, f * z ^ k + g * z ^ j, add_mem (mul_mem hf (pow_mem w338755 k)) (mul_mem hg (pow_mem w338755 j)),
      w610035 (w656992 hd w579332) ?_, ?_⟩
    · rw [add_comm j k]; exact w656992 hd' w004750
    · rw [map_add, map_add, map_mul, map_mul, map_pow, map_pow, ← he, ← w681963, pow_add]; ring
  zero_mem' := ⟨0, 0, zero_mem _, w484189 0, by simp⟩
  neg_mem' := by
    rintro a ⟨j, f, hf, hd, he⟩
    exact ⟨j, -f, neg_mem hf, w062769 hd, by rw [map_neg, map_neg, ← he]; ring⟩

def w525486 (ev : X → R →+* ℂ) (Φ : F →+* Ω) (w381933 : Subring F) (z : R) (d : ℕ) : AddSubgroup R where
  carrier := {r | w422588 ev d r ∧ ∃ w ∈ w381933, Φ w * algebraMap R Ω z ^ d = algebraMap R Ω r}
  zero_mem' := ⟨w484189 d, 0, zero_mem _, by simp⟩
  add_mem' := by
    rintro r r' ⟨hd, w, hw, he⟩ ⟨hd', w', hw', w681963⟩
    exact ⟨w610035 hd hd', w + w', add_mem hw hw', by rw [map_add, map_add, ← he, ← w681963]; ring⟩
  neg_mem' := by
    rintro r ⟨hd, w, hw, he⟩
    exact ⟨w062769 hd, -w, neg_mem hw, by rw [map_neg, map_neg, ← he]; ring⟩

theorem w048552 (d e : ℕ) (x y : R) (hx : x ∈ w525486 ev Φ w381933 z d) (hy : y ∈ w525486 ev Φ w381933 z e) :
    x * y ∈ w525486 ev Φ w381933 z (d + e) := by
  obtain ⟨hd, w, hw, he⟩ := hx; obtain ⟨hd', w', hw', w681963⟩ := hy
  exact ⟨w656992 hd hd', w * w', mul_mem hw hw', by rw [map_mul, map_mul, pow_add, ← he, ← w681963]; ring⟩

theorem w721725 : (1 : R) ∈ w525486 ev Φ w381933 z 0 := ⟨w088159, 1, one_mem _, by simp⟩

end w532874

section w930257
variable {T : w397618.w534253}

theorem w123719 {j : ℕ} {f : T.R} : w422588 (fun x => (T.ev x).toRingHom) j f ↔ T.v593690 j f := Iff.rfl

theorem w767387 (g : T.R) (hg : ∀ x, (T.ev x).toRingHom g = 0) : g = 0 := by
  by_contra w713276
  have h1 : LinearIndepOn w397618.w340002 id ({g} : Set T.R) := (linearIndepOn_singleton_iff w397618.w340002).2 w713276
  exact (linearIndepOn_singleton_iff ℂ).1 (T.ind _ h1) (funext fun x => hg x)

theorem w940958 (f : T.R) : ∃ (N : ℕ) (g : ℕ → T.R), (∀ j, w422588 (fun x => (T.ev x).toRingHom) j (g j)) ∧
    f = ∑ j ∈ Finset.range N, g j := T.w779923 f

theorem w357520 (c : w397618.w340002) : w422588 (fun x => (T.ev x).toRingHom) 0 (algebraMap w397618.w340002 T.R c) := fun s x => by
  show T.ev (s • x) (algebraMap _ _ c) = s.1 ^ 0 * T.ev x (algebraMap _ _ c)
  rw [AlgHom.commutes, AlgHom.commutes, pow_zero, one_mul]

theorem w619161 (m : T.w558391) (V : ValuationSubring ℂ) (A : Subgroup T.G) (f : T.R) :
    f ∈ m.B V A ↔ (∀ g ∈ A, T.ρ g f = f) ∧ IsIntegral (m.A V ⊤) f := by
  constructor
  · intro hf
    let S : Subring T.R :=
      { carrier := {f | (∀ g ∈ A, T.ρ g f = f) ∧ IsIntegral (m.A V ⊤) f}
        mul_mem' := fun ha hb => ⟨fun g hg => by rw [map_mul, ha.1 g hg, hb.1 g hg], ha.2.mul hb.2⟩
        one_mem' := ⟨fun g _ => map_one _, isIntegral_one⟩
        add_mem' := fun ha hb => ⟨fun g hg => by rw [map_add, ha.1 g hg, hb.1 g hg], ha.2.add hb.2⟩
        zero_mem' := ⟨fun g _ => map_zero _, isIntegral_zero⟩
        neg_mem' := fun ha => ⟨fun g hg => by rw [map_neg, ha.1 g hg], ha.2.neg⟩ }
    exact (Subring.closure_le (t := S)).2 (fun f hf => hf) hf
  · intro hf; exact Subring.subset_closure hf

theorem w674394 (g : T.G) (f : T.R) : T.ext (T.ρ g).toRingEquiv (T.ι f) = T.ι (T.ρ g f) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _

end w930257

theorem w637151 : w262357 := by
  intro D C s K T o m ε W ψ l H N w326185 V i hζ a
  classical
  set ev : T.X → T.R →+* ℂ := fun x => (T.ev x).toRingHom with w000881
  set Φ : W.F →+* T.Ω := T.φ.comp ψ.toRingHom with w149044
  have hΦ : Function.Injective Φ := Φ.injective
  have w064575 : ∀ b, Φ b = T.φ (ψ b) := fun _ => rfl
  set z := m.z (ε.symm i) with w080598
  have w246566 : ∀ l', T.φ (ψ (W.ζ 1 l')) * T.ι T.ν = T.ι (m.z (ε.symm l')) := fun l' => by
    simpa using w326185.w959335 1 l'
  have hν : T.ι T.ν ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective T.R T.Ω)).2 T.w450665.1
  have w694545 : T.φ (ψ (W.ζ 1 i)) ≠ 0 := (map_ne_zero_iff _ hΦ).2 hζ
  have hz : T.ι z ≠ 0 := by rw [w080598, ← w246566 i]; exact mul_ne_zero w694545 hν
  have hfi : ∀ l', T.φ (ψ (W.f i l')) * T.ι z = T.ι (m.z (ε.symm l')) := fun l' => by
    rw [w080598, ← w246566 i, ← w246566 l', w128585.f, map_div₀, map_div₀]; field_simp
  have hc : ∀ c : w397618.w340002, T.φ (ψ (algebraMap w397618.w340002 W.F c)) = T.ι (algebraMap w397618.w340002 T.R c) := w326185.cs
  have w338755 : z ∈ m.A V ⊤ := Subring.subset_closure (Or.inr ⟨_, rfl⟩)
  have w775185 : w422588 ev 1 z := m.w617143 _
  have w970366 : ∀ c : w397618.w340002, (c : ℂ) ∈ V.toSubring → algebraMap w397618.w340002 T.R c ∈ m.A V ⊤ := fun c w093242 =>
    Subring.subset_closure (Or.inl ⟨c, ⟨w093242, by simp⟩, rfl⟩)
  have h1f : ∀ b ∈ W.Z V.toSubring i, ∃ j, ∃ f ∈ m.A V ⊤, w422588 ev j f ∧ Φ b * algebraMap T.R T.Ω z ^ j =
      algebraMap T.R T.Ω f := fun b hb =>
    (w319990 (S := w085814 ev Φ (m.A V ⊤) z w338755 w775185)
      (w647731 fun c w093242 => ⟨0, algebraMap w397618.w340002 T.R c, w970366 c w093242, w357520 c, by rw [pow_zero, mul_one]; exact hc c⟩)
      (fun l' => ⟨1, m.z (ε.symm l'), Subring.subset_closure (Or.inr ⟨_, rfl⟩), m.w617143 _, by rw [pow_one]; exact hfi l'⟩)) hb
  have hgen : ∀ x ∈ (T.w220534 V ⊤ : Set T.R) ∪ Set.range m.z, ∃ d, x ∈ w525486 ev Φ (W.Z V.toSubring i) z d := by
    rintro x (⟨c, w093242, rfl⟩ | ⟨k, rfl⟩)
    · exact ⟨0, w357520 c, algebraMap w397618.w340002 W.F c, le_sup_left (a := w220534 W.F V.toSubring) (w320738 w093242.1),
        by rw [pow_zero, mul_one]; exact hc c⟩
    · refine ⟨1, m.w617143 k, W.f i (ε k), w706542 _, ?_⟩
      rw [pow_one]; have := hfi (ε k); rwa [Equiv.symm_apply_apply] at this
  have w554030 : ∀ f ∈ m.A V ⊤, ∃ b : ℕ →₀ T.R, (∀ d, w422588 ev d (b d) ∧ ∃ w ∈ W.Z V.toSubring i,
      Φ w * algebraMap T.R T.Ω z ^ d = algebraMap T.R T.Ω (b d)) ∧ (b.sum fun _ v => v) = f := fun f hf => by
    obtain ⟨b, hb, hbs⟩ := w299295 (w525486 ev Φ (W.Z V.toSubring i) z) w048552 w721725 hgen hf
    exact ⟨b, hb, hbs⟩
  have c1 := w819669 (A := m.A V ⊤) w767387 hΦ hz h1f w554030
  have hr : ∀ b, ∃ j f g, w422588 ev j f ∧ w422588 ev j g ∧ Φ b = algebraMap T.R T.Ω f / algebraMap T.R T.Ω g := fun b =>
    (T.w101846 (T.φ (ψ b))).1 (RingHom.mem_range.2 ⟨ψ b, rfl⟩)
  have c2 : ∀ b, b ∈ W.w473227 (W.Z V.toSubring i) ↔ ∃ j, ∃ f ∈ m.B V ⊥, T.v593690 j f ∧ T.φ (ψ b) * T.ι z ^ j = T.ι f := by
    intro b
    constructor
    · intro hb
      obtain ⟨j, f, hfi', hfd, hfe⟩ := w230126 w767387 w940958 hz w338755 w775185 hr h1f hb
      exact ⟨j, f, (w619161 m V ⊥ f).2 ⟨fun g hg => by rw [Subgroup.mem_bot.1 hg, map_one]; rfl, hfi'⟩, hfd, hfe⟩
    · rintro ⟨j, f, hfB, hfd, hfe⟩
      exact w505767 w767387 hΦ hz w554030 ((w619161 m V ⊥ f).1 hfB).2 hfd hfe
  refine ⟨c1 a, c2 a, fun M A hM hA => ?_⟩
  have w804382 : ∀ g ∈ A, T.ρ g z = z := fun g hg => by
    obtain ⟨γ, hγ, w609581⟩ := hA g |>.1 hg
    have w044346 : g ∈ m.Γ := (w326185.is.1.w499190 g).2 ⟨γ, w912113 hM.2 hγ, w609581⟩
    exact (m.full z).2 (Algebra.subset_adjoin ⟨_, rfl⟩) g w044346
  rw [w128585.B, Subring.mem_inf, w002804, w993411]
  constructor
  · rintro ⟨w980278, hIc⟩
    obtain ⟨j, f, hfB, hfd, hfe⟩ := (c2 a).1 hIc
    refine ⟨j, f, (w619161 m V A f).2 ⟨fun g hg => ?_, ((w619161 m V ⊥ f).1 hfB).2⟩, hfd, hfe⟩
    obtain ⟨γ, hγ, w609581⟩ := (hA g⁻¹).1 (inv_mem hg)
    rw [one_mul, mul_one] at w609581
    have h1 : W.π (o.mat g⁻¹) a = a := by rw [w609581]; exact w980278 γ hγ
    have h2 := w326185.pi g⁻¹ a
    rw [h1, inv_inv] at h2
    apply IsFractionRing.injective T.R T.Ω
    calc T.ι (T.ρ g f) = T.ext (T.ρ g).toRingEquiv (T.ι f) := (w674394 g f).symm
      _ = T.ext (T.ρ g).toRingEquiv (T.φ (ψ a) * T.ι z ^ j) := by rw [hfe]
      _ = T.ext (T.ρ g).toRingEquiv (T.φ (ψ a)) * T.ι (T.ρ g z) ^ j := by rw [map_mul, map_pow, w674394]
      _ = T.φ (ψ a) * T.ι z ^ j := by rw [← h2, w804382 g hg]
      _ = T.ι f := hfe
  · rintro ⟨j, f, hfB, hfd, hfe⟩
    obtain ⟨hfix, hfi'⟩ := (w619161 m V A f).1 hfB
    refine ⟨fun γ hγ => ?_, w505767 w767387 hΦ hz w554030 hfi' hfd hfe⟩
    obtain ⟨g, hg⟩ := (o.inj.2 (w277309 γ.1)).2 ⟨1, w316940 hγ⟩
    have hgA : g ∈ A := (hA g).2 ⟨γ, hγ, by rw [one_mul, mul_one, hg]⟩
    have h2 := w326185.pi g a
    rw [← hg]
    apply hΦ
    rw [w064575, w064575, h2]
    apply mul_right_cancel₀ (pow_ne_zero j hz)
    calc T.ext (T.ρ g⁻¹).toRingEquiv (T.φ (ψ a)) * T.ι z ^ j
        = T.ext (T.ρ g⁻¹).toRingEquiv (T.φ (ψ a)) * T.ι (T.ρ g⁻¹ z) ^ j := by rw [w804382 g⁻¹ (inv_mem hgA)]
      _ = T.ext (T.ρ g⁻¹).toRingEquiv (T.φ (ψ a) * T.ι z ^ j) := by rw [map_mul, map_pow, w674394]
      _ = T.ext (T.ρ g⁻¹).toRingEquiv (T.ι f) := by rw [hfe]
      _ = T.ι (T.ρ g⁻¹ f) := w674394 _ _
      _ = T.ι f := by rw [hfix g⁻¹ (inv_mem hgA)]
      _ = T.φ (ψ a) * T.ι z ^ j := hfe.symm


end w581521.w167885
