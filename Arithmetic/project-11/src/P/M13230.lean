import P.M65210
import P.M81211
import P.M42359

open scoped NNReal BigOperators
noncomputable section
namespace w403962.w895625
open w439130
open w357961 w357961.w560388.w846893 MvPolynomial
open w357961.w560388 (w689164 w850890)

variable [v074912]

section w794256
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

private theorem w020830 {Q : v129527 (w080701.w702044 p) fun _ : ι => n} {x : ℝ} :
    v823908.w928214 (κ := κ) (φ := φ) (s := s) p n Q ∈ w271546 p (v823908.w651953 ι κ φ n s)
        _ 1 x ↔ Q ∈ w271546 p _ _ 1 x := by
  classical
  have h : ∀ l : ι, (fun _ : ι => n) l = v823908.w651953 ι κ φ n s (Sum.inl l) := fun _ => rfl
  refine ⟨fun hQ => w606670.2 fun a ha => ?_, fun hQ => w270500.w682818 h (ω := 1) hQ⟩
  have inj : Function.Injective (v823908.w809312 (ι := ι) (κ := κ) (φ := φ) (s := s) n) :=
      fun v w e => by
    have e' := congrArg Subtype.val e
    have e1 : (Sum.inl v.1.1 : v823908.w988133 ι κ φ s) = Sum.inl w.1.1 := congrArg Prod.fst e'
    have e2 : (v823908.w809312 (κ := κ) (φ := φ) (s := s) n v).1.2 = (v823908.w809312 (κ := κ)
        (φ := φ) (s :=
        s) n w).1.2 :=
      congrArg Prod.snd e'
    exact Subtype.ext (Prod.ext (Sum.inl.inj e1) e2)
  have := w606670.1 hQ (Finsupp.mapDomain (v823908.w809312 n) a) (by
    rw [v823908.w928214, support_rename_of_injective inj]
    exact Finset.mem_image_of_mem _ ha)
  exact (w270500.w772912 h 1 a).symm.trans_le this

private theorem w838972 {i j : Fin s} (h : j ≤ i) (l : v823908.w988133 ι κ φ s) : w502878
    (v823908.w692926 κ j) l ≤ w502878
    (v823908.w692926 κ i) l := by
  have sub : l ∈ v823908.w692926 (ι := ι) (φ := φ) κ j → l ∈ v823908.w692926 (ι := ι)
      (φ := φ) κ i := by
    simp only [v823908.w692926, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases l with l | l | l | ⟨a, l⟩ | l
    exacts [id, id, id, fun h' => h'.trans h, id]
  unfold w502878
  split_ifs with h1 h2
  exacts [le_rfl, absurd (sub h1) h2, zero_le_one, le_rfl]

private theorem w406127 {N : ℝ} {y : v823908.v819083 ι s (v823908.w300870 ι n s k) →
    v823908.w988133 ι κ φ s → ℤ}
    (x : w095908 ι φ s k) (j : Fin s) {i : ℕ}
    (h : (j : ℕ) < i) : v823908.w217893 p (v823908.w651953 ι κ φ n s) N y (w988748 κ n x j)
        ≤ v823908.w217893 p (v823908.w651953 ι κ φ n s) N y
        (w661823 κ n x i) := by
  induction i, h using Nat.le_induction with
  | base =>
    rw [w661823, dif_pos j.2, v823908.w201616]
    exact le_sup_right
  | succ i _ ih =>
    rw [w661823]
    split_ifs
    · rw [v823908.w201616]
      exact le_sup_of_le_left ih
    · exact ih
end w794256


theorem w430903 : w579666 := by
  intro h1f w249836 w170105 w518698 w525934 w926846 ι κ φ _ _ _ n s k c1 c2 w915672 w905775 w383179 w859586 z ρ u g τ γ x p _ N y' hA hρ
      hu _ hN _ hy
  have w550517 := w859586.le
  have hk : 1 ≤ k := by omega
  have hk' : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hθ := v823908.w854359 (s := s) hk
  have w467238 : 3 ≤ v823908.w004386 k s * N := w859586.theta.trans (mul_le_mul_of_nonneg_left hN hθ.le)
  have w595136 : 0 < N := (mul_pos_iff_of_pos_left hθ).1 (by linarith)
  have hq : v823908.w871036 k = k * k + k := by rw [v823908.w871036]; ring
  have w058584 : (k : ℝ) ≤ k * k := le_mul_of_one_le_left (by linarith) hk'
  obtain ⟨w116464, w175369⟩ := w170105 ι κ φ n s k ρ u p w905775 hρ hu
  obtain ⟨r, hr⟩ : ∃ r : w300491 p κ (v129527 (w080701.w702044 p) fun _ : ι => n),
    r = fun c => aeval (w317477 p (fun _ : ι => n) (w080701.w702044 p)) (ρ c) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : ℕ → φ → v129527 (w080701.w702044 p) fun _ : ι => n,
    U = fun j f => w199037 p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f := ⟨_, rfl⟩
  have hY := w518698 h1f ι κ φ n s k c1 c2 w915672 w905775 w383179 w550517 z ρ u p N y' hρ hy
  have hπ := w525934 h1f ι κ φ n s k c1 c2 w915672 w905775 w383179 w550517 z ρ u p N y' hu hy
  have hcp := w926846 h1f ι κ φ n s k c1 c2 w915672 w905775 w383179 w550517 z ρ u p N y' hy
  have w469651 := w249836 ι κ φ n s k c1 c2 w915672 w905775 w383179 w550517 g τ γ x p N hA hN
  rw [← hr] at w175369 hY ⊢
  rw [← hU]
  have hm : ∀ j, (v823908.w001238 k s (j + 1) N : ℝ) ≤ v823908.w749975 k s (j + 1) * N :=
      fun j =>
    Nat.floor_le (mul_pos (v823908.w124505 hk j) w595136).le
  have w728137 : ∀ (j : ℕ) (P : Fin (v823908.w001238 k s (j + 1) N) → v129527 (w080701.w702044 p)
      fun _ : ι => n),
      (∀ a, P a ∈ v823908.w658734 p n k r τ γ U j) →
      ∏ a, v823908.w928214 (κ := κ) (φ := φ) (s := s) p n (P a) ∈ w271546 p (v823908.w651953
          ι κ φ n s) _ 1 (N / 4) :=
          fun j P hP => by
    rw [← map_prod, w020830]
    refine v823908.w804917 ?_ (v823908.w438991 (v823908.w155474 j) _ (w588314
        hP))
    have h1 := mul_le_mul_of_nonneg_right (v823908.w682733 (s := s) hk (j + 1))
        w595136.le
    have h2 := mul_le_mul (hm j) (show
        (k : ℝ) ≤ v823908.w871036 k
            by linarith) (by linarith) (mul_pos (v823908.w124505 hk j) w595136).le
    linarith
  have hI : w783971 p (w080701.w702044 p) n k r ≤ w271546 p _ _ 1 (k * k) := by
    rintro _ ⟨B, hB, rfl⟩
    refine w779198 (ev (w080701.w702044 p)
        (fun _ : κ => n) r) fun a ha => v823908.w804917 ?_
        (w020830.1 (w175369 a))
    exact mul_le_mul_of_nonneg_left (w606670.1 hB.2 a ha) (by linarith)
  suffices H : ∀ (j : ℕ) (i : Fin s), (i : ℕ) = j →
      ∀ P : Fin (v823908.w001238 k s (i + 1) N) → v129527 (w080701.w702044 p) fun _ : ι => n, (∀ a,
          P a ∈ v823908.w658734 p n k r τ γ U i) →
      ∀ R : v129527 (w080701.w702044 p) (v823908.w651953 ι κ φ n s), R ∈ w271546 p _ _ (w502878
          (v823908.w692926 κ i)) (v823908.w936705 k s
          (i + 1) * N) →
        R ∈ w271546 p _ _ 1 (v823908.w273444 k s (i + 1) * N) →
        (∏ a, v823908.w928214 (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈ v823908.w217893
            p (v823908.w651953 ι κ φ n s) N y'
            (w988748 κ n x i) from
    fun i P hP R h1 h2 => v823908.w853577.1 (H _ i rfl P hP R h1 h2)
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro i hij P hP R hR1 w043364
  subst hij
  have hs : 0 < s := i.pos
  have w450665 := mul_le_mul_of_nonneg_right (v823908.w138054 hk hs (show (i : ℕ) + 1 ≤ s from i.2))
      w595136.le
  have w095620 := mul_le_mul_of_nonneg_right (v823908.w138054 hk hs i.2.le) w595136.le
  have hqm : v823908.w871036 k * v823908.w001238 k s (i + 1) N + v823908.w273444 k s (i + 1)
      * N ≤ v823908.w273444 k s i * N := by
    have := mul_le_mul_of_nonneg_left (hm i) (v823908.w318020 hk).le
    rw [v823908.w410094 i.2]
    linarith
  have w903384 : (∏ a, v823908.w928214 (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈ w722469 p
      (v823908.w651953 ι κ φ n s)
      (w080701.w702044 p) N :=
    w270500.w521463 (w294710 (w728137 i P hP) w043364) (by linarith)
  refine v823908.w647864 (v823908.w853577.2 ⟨w903384, w469651 i _ P (hm i)
      (fun a => (hP a).1) R hR1⟩) fun w hw => ?_
  obtain ⟨pl, w618899, rfl⟩ := List.mem_map.1 hw
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 w618899
  obtain ⟨w659517, w979360⟩ := hA.1 i f (List.mem_filter.1 hf).2
  have w239167 : g i f ≤ k := w659517 ▸ Nat.lt_succ_iff.1 (x.2.2.1 i f).2
  have w257115 : (1 : ℝ) ≤ g i f := Nat.one_le_cast.2 w979360
  have w698313 : (g i f : ℝ) ≤ k := Nat.cast_le.2 w239167
  show _ ∈ v823908.w217893 p (v823908.w651953 ι κ φ n s) N y' (((w661823 κ n x i ⊓
      w140159 κ n i) ⊓ v823908.w534803 κ n) ⊓
    .atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (v823908.w770292 k s (i + 1) (x.2.2.1 i
        f) + v823908.w004386 k s)))
  rw [v823908.w201616, v823908.w201616, v823908.w201616, w659517]
  obtain ⟨Z₀, w901225⟩ : ∃ Z₀, Z₀ = v823908.w217893 p (v823908.w651953 ι κ φ n s) N y'
      (w661823 κ n x i) ⊔ v823908.w217893 p
      (v823908.w651953 ι κ φ n s) N y' (w140159 κ n i) ⊔
    v823908.w217893 p (v823908.w651953 ι κ φ n s) N y' (v823908.w534803 κ n) ⊔
        v823908.w217893 p (v823908.w651953 ι κ φ n s) N y'
      (.atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (v823908.w770292 k s (i + 1) (g i f) +
          v823908.w004386 k s))) := ⟨_,
          rfl⟩
  have w880167 : v823908.w217893 p (v823908.w651953 ι κ φ n s) N y' (w661823 κ n x i) ≤ Z₀ :=
    w901225 ▸ le_sup_of_le_left (le_sup_of_le_left le_sup_left)
  have w459459 : v823908.w217893 p (v823908.w651953 ι κ φ n s) N y' (w140159 κ n i) ≤ Z₀ := w901225 ▸
      le_sup_of_le_left
      (le_sup_of_le_left le_sup_right)
  have w910328 : v823908.w217893 p (v823908.w651953 ι κ φ n s) N y' (v823908.w534803 κ n) ≤
      Z₀ := w901225 ▸ le_sup_of_le_left le_sup_right
  have w226452 : v823908.w217893 p (v823908.w651953 ι κ φ n s) N y'
      (.atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (v823908.w770292 k s (i + 1)
          (g i f) + v823908.w004386 k s))) ≤ Z₀ := w901225 ▸ le_sup_right
  rw [← w901225]
  obtain ⟨Z, w512847⟩ : ∃ Z : Submodule (w080701.w702044 p) (v129527 (w080701.w702044 p) fun _ : ι => n),
      ∀ X, X ∈ Z ↔ v823908.w928214 (κ := κ) (φ := φ) (s := s) p n X * R ∈ Z₀ :=
    ⟨Z₀.comap (LinearMap.mulRight _ R ∘ₗ (v823908.w928214 (κ := κ) (φ := φ) (s := s) p
        n).toLinearMap),
        fun _ => Iff.rfl⟩
  rw [← map_prod, ← w512847]
  obtain ⟨b, hb⟩ : ∃ b, b = ⌊3 * v823908.w004386 k s * N⌋₊ + 1 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 1 + ∑ a ∈ Finset.range i, v823908.w001238 k s (a + 1) N := ⟨_, rfl⟩
  have w747348 : 3 * v823908.w004386 k s * N < b :=
      by rw [hb]; push_cast; exact Nat.lt_floor_add_one _
  have w583709 : (b : ℝ) ≤ 3 * v823908.w004386 k s * N + 1 := by
    rw [hb]; push_cast; linarith [Nat.floor_le (show 0 ≤ 3 * v823908.w004386 k s * N by positivity)]
  have w895170 : (c : ℝ) ≤ 1 + 2 * v823908.w749975 k s i * N := by
    have h1 := mul_le_mul_of_nonneg_right (v823908.w180944 hk i.2.le) w595136.le
    have h2 := Finset.sum_le_sum fun a (_ : a ∈ Finset.range i) => hm a
    rw [Finset.sum_mul] at h1
    rw [hc]; push_cast; linarith
  have m1 : v823908.w749975 k s (i + 1) * N < v823908.w001238 k s (i + 1) N + 1 :=
      Nat.lt_floor_add_one _
  have s1 := v823908.w439502 hk i.2
  have s2 := v823908.w216459 hk i.2
  have w233016 := mul_le_mul_of_nonneg_right s1 w595136.le
  have w482765 := mul_le_mul_of_nonneg_right s2 w595136.le
  obtain ⟨E, hE⟩ : ∃ E, v823908.w001238 k s (i + 1) N = E + b + c := by
    have : b + c ≤ v823908.w001238 k s (i + 1) N := by
      have : ((b + c : ℕ) : ℝ) ≤ v823908.w001238 k s (i + 1) N := by push_cast; linarith
      exact_mod_cast this
    exact ⟨v823908.w001238 k s (i + 1) N - (b + c), by omega⟩
  have w745764 : (v823908.w001238 k s (i + 1) N : ℝ) = E + b + c := by exact_mod_cast hE
  have w465394 : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  have w277002 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have c0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  rw [w745764, hq] at hqm
  have hle : ((Submodule.span _
      {U i f} ⊔ w783971 p _ n k r ⊔ null p _ n k r τ γ U i) * w271546 p _ _ 1 k) ^
      v823908.w001238 k s (i + 1) N ≤ Z := by
    rw [hE]
    refine v823908.w579413 (y := k * k) ?_ hI ((v823908.w481511 i).trans
        (v823908.w804917 w058584)) ?_ ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem, hU]
      exact v823908.w804917 (mul_le_mul_of_nonneg_right w698313
          (by linarith)) (w539713 (w020830.1 (w116464 i i.2 f)) _)
    · rw [Submodule.span_pow, Set.singleton_pow, Submodule.mul_le]
      intro a ha C hC
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 ha
      rw [smul_mul_assoc]
      refine Z.smul_mem t ((w512847 _).2 ?_)
      have hg : v823908.w770292 k s (i + 1) (g i f) = g i f * (v823908.w749975 k s
          (i + 1) - 2 * v823908.w749975 k s i - 4 * v823908.w004386 k s) - 4 *
              v823908.w004386 k s := by
        rw [v823908.w770292, v823908.w477834, Nat.add_sub_cancel]
        refine max_eq_right ?_
        have := le_mul_of_one_le_left (show 0 ≤ v823908.w749975 k s
            (i + 1) - 2 * v823908.w749975 k s i - 4 * v823908.w004386 k s by linarith) w257115
        linarith
      have := v823908.w853577.2 (hπ i f (v823908.w770292 k s (i + 1) (g i f)) (g i f *
          E) _ _ (le_max_left _ _) (by
        have h1 : (v823908.w749975 k s (i + 1) - 2 * v823908.w749975 k s i - 4 *
            v823908.w004386 k s) * N ≤ E := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ g i f)
        rw [hg]; push_cast; linarith) (w294710 (w020830.2 hC) w043364) (by
        have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right w698313 w465394)
            (by linarith : (0 : ℝ) ≤ k)
        push_cast; linarith))
      rw [v823908.w201616] at this
      rw [hU, map_mul, ← pow_mul, map_pow, mul_assoc]
      exact sup_le w459459 w226452 this
    · rw [w783971, ← Submodule.map_pow, Submodule.mul_le]
      rintro _ ⟨B, hB, rfl⟩ C hC
      refine w779198 (ev (w080701.w702044 p) (fun _ : κ => n) r) (Z := Z.comap
          (LinearMap.mulRight _ C))
        fun a ha => (w512847 _).2 ?_
      have h1 := w910113.1 (v823908.w243305 inf_le_left b hB) a ha
      have h2 := mul_le_mul_of_nonneg_left (w606670.1 (v823908.w438991 inf_le_right b hB) a
          ha)
          (by linarith : (0 : ℝ) ≤ k)
      have := v823908.w853577.2 (hY i a _ _
          (by linarith) (w294710 (w020830.2 hC) w043364) (by push_cast; linarith))
      rw [v823908.w201616] at this
      rw [LinearMap.mulRight_apply, map_mul, mul_assoc]
      exact sup_le w459459 w910328 this
    · rw [hc]
      refine v823908.w362186
          (fun a => v823908.w001238 k s (a + 1) N) i _ fun j hj => ?_
      rw [← hc, Submodule.mul_le]
      intro a ha C hC
      refine w170738 (Z := Z.comap (LinearMap.mulRight _ C))
          (fun P' hP' => (w512847 _).2 ?_) ha
      have hC' : C ∈ w271546 p _ _ 1 ((k * k + k) * (E + b + c)) := by
        refine v823908.w804917 ?_ hC
        have := mul_le_mul_of_nonneg_left w058584 c0
        push_cast; linarith
      obtain ⟨S, hS, hΓ⟩ := hcp i C _ _ _
          (by omega) hC' (w294710 (w728137 j P' hP') w043364) (by linarith)
      rw [LinearMap.mulRight_apply, map_mul, map_prod, mul_comm _ (v823908.w928214 p n C),
          mul_assoc]
      refine (Submodule.sub_mem_iff_left _ (Z₀.sum_mem
          fun J w513829 => ?_)).1 (w459459 (v823908.w853577.2 hΓ))
      have hjs : j < s := hj.trans i.2
      rw [mul_left_comm]
      refine w880167 (w406127 x ⟨j, hjs⟩ hj (ih j hj ⟨j, hjs⟩ rfl P' hP' _ ?_ ?_))
      · have h1 : R ∈ w271546 p _ _ (w502878 (v823908.w692926 κ (⟨j, hjs⟩ : Fin s))) (v823908.w936705
          k s (i + 1) * N) :=
          w606670.2 fun a ha =>
          (w946431 (w838972 (show (⟨j, hjs⟩ : Fin s) ≤ i from hj.le)) a).trans
              (w606670.1 hR1 a ha)
        refine v823908.w804917 ?_ (w294710 ((hS J w513829).2.2 ⟨j, hjs⟩ hj) h1)
        have := mul_le_mul_of_nonneg_right (v823908.w318937 hk (show j + 1 < i + 1
            by omega) i.2) w595136.le
        show _ ≤ v823908.w936705 k s (j + 1) * N
        linarith
      · refine v823908.w804917 ?_ (w294710 (hS J w513829).2.1 w043364)
        have := mul_le_mul_of_nonneg_right (v823908.w075278 hk (show j + 1 ≤ i from hj)
            i.2.le) w595136.le
        show _ ≤ v823908.w273444 k s (j + 1) * N
        linarith
  exact hle (w588314 fun a => (Submodule.mem_iInf _).1 (hP a).2 f)

end w403962.w895625
