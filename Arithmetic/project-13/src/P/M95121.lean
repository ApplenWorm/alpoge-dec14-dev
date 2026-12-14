import P.M76373
import P.M31250

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w949381.w391179.Over
open w357961 w357961.w560388.w846893 MvPolynomial NumberField w439130.w906888 w439130.w906888.v285448
  w949381.w576900
open w357961.w560388 (w689164 w850890)
variable [v074912]

namespace w369062

theorem w807447 {K σ A : Type} [Field K] [CommRing A] [Algebra K A]
    (ψ : MvPolynomial σ K →ₐ[K] A)
    {Z : Submodule K A} {B : MvPolynomial σ K} (h : ∀ a ∈ B.support, ψ (monomial a 1) ∈ Z) :
        ψ B ∈ Z := by
  rw [B.as_sum, map_sum]
  refine Z.sum_mem fun a ha => ?_
  have e : (monomial a (B.coeff a) : MvPolynomial σ K) = B.coeff a • monomial a 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [e, map_smul]
  exact Z.smul_mem _ (h a ha)

section w731238
variable {L V : Type} [Fintype L] [DecidableEq L] {p : ℕ} [Fact p.Prime] {dep : L → ℕ} {N : ℝ}
  {y : V → L → v608917 p}

def w449815 (p : ℕ) [Fact p.Prime] (dep : L → ℕ) (N : ℝ) (y : V → L → v608917 p)
    (w : w689164 (w667447 L V)) :
    Submodule (w080701.w702044 p) (v129527 (w080701.w702044 p) dep) :=
  (w938566 p dep N y w).map (w722469 p dep (w080701.w702044 p) N).subtype

omit [Fintype L] in
theorem w876127 {w : w689164 (w667447 L V)} {Q : v129527 (w080701.w702044 p) dep} :
    Q ∈ w449815 p dep N y w ↔ w612697 p dep N y w Q :=
  ⟨fun ⟨x, hx, e⟩ => e ▸ ⟨x.2, hx⟩, fun ⟨h, hx⟩ => ⟨⟨Q, h⟩, hx, rfl⟩⟩

omit [Fintype L] in
theorem w454063 (w w' : w689164 (w667447 L V)) :
    w449815 p dep N y (w ⊓ w') = w449815 p dep N y w ⊔ w449815 p dep N y w' :=
  Submodule.map_sup _ _ _

omit [Fintype L] in
theorem w039775 {w : w689164 (w667447 L V)} {l : List (w689164 (w667447 L V))}
    {Q : v129527 (w080701.w702044 p) dep}
    (h : Q ∈ w449815 p dep N y w) (hl : ∀ x ∈ l, Q ∈ w449815 p dep N y x) :
    Q ∈ w449815 p dep N y (.v350108 w l) := by
  induction l with
  | nil => exact h
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := w876127.1 (hl x List.mem_cons_self)
    obtain ⟨h0, h3⟩ := w876127.1 (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
    exact w876127.2 ⟨h1, h2, h3⟩
end w731238

theorem w850691 {ι κ : Type} [Fintype ι] [Fintype κ] {n s k : ℕ} {p : ℕ}
    [Fact p.Prime] {N : ℝ}
    {y : w996845 ι s (w067630 ι n s k) → w534253 ι κ Unit s → v608917 p} (x : v167553 ι Unit s k) (j : Fin s) {i : ℕ}
    (h : (j : ℕ) < i) :
    w449815 p (w198376 ι κ Unit n s) N y (w120647 κ n x j) ≤
        w449815 p (w198376 ι κ Unit n s) N y (w489150 κ n x i) := by
  induction i, h using Nat.le_induction with
  | base =>
    rw [w489150]
    split_ifs with h'
    · rw [w454063]
      exact le_sup_right
    · exact absurd j.2 h'
  | succ i _ ih =>
    rw [w489150]
    split_ifs
    · rw [w454063]
      exact le_sup_of_le_left ih
    · exact ih

end w369062

open w369062

theorem w625677 : w369062 := by
  intro w410011 w249836 w170105 w518698 w525934 w926846 ι κ _ _ n s k c1 c2 w905775 w383179 w859586 p _ z ρ pl g τ γ x N hA hρ _ hN _
  have w550517 := w859586.le
  have hk : 1 ≤ k := by omega
  have w915672 : Fintype.card Unit ≤ k := by simpa using hk
  have hk' : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hθ := w316011 (s := s) hk
  have w467238 : 3 ≤ w864701 k s * N := w859586.theta.trans (mul_le_mul_of_nonneg_left hN hθ.le)
  have w595136 : 0 < N := (mul_pos_iff_of_pos_left hθ).1 (by linarith)
  have hq : w443216 k = k * k + k := by rw [w443216]; ring
  have w058584 : (k : ℝ) ≤ k * k := le_mul_of_one_le_left (by linarith) hk'
  obtain ⟨w116464, w175369⟩ := w170105 ι κ n s k p ρ pl w905775 hk hρ
  obtain ⟨r, hr⟩ : ∃ r : w300491 p κ (v129527 (w080701.w702044 p) fun _ : ι => n), r = w345619 p n ρ := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : ℕ → Unit → v129527 (w080701.w702044 p) fun _ : ι => n,
    U = fun j (_ : Unit) => w199037 p _ _ (X (pl j)) ^ g j := ⟨_, rfl⟩
  obtain ⟨y', hy'⟩ : ∃ y' : w996845 ι s (w067630 ι n s k) → w534253 ι κ Unit s → v608917 p,
    y' = w197712 (s := s) (k := k) n z ρ pl := ⟨_, rfl⟩
  have hY := w518698 w410011 ι κ n s k c1 c2 w905775 w383179 w550517 p z ρ pl N hρ
  have hπ := w525934 w410011 ι κ n s k c1 c2 w905775 w383179 w550517 p z ρ pl N
  have hcp := w926846 w410011 ι κ n s k c1 c2 w905775 w383179 w550517 p z ρ pl N
  have w469651 := w249836 ι κ Unit n s k c1 c2 w915672 w905775 w383179 w550517 (fun j _ => g j) τ γ x p N hA hN
  rw [← hr] at w175369 hY ⊢
  rw [← hy'] at hY hπ hcp ⊢
  rw [← hU]
  have hm : ∀ j, (w922812 k s (j + 1) N : ℝ) ≤ w591178 k s (j + 1) * N := fun j =>
    Nat.floor_le (mul_pos (w437994 hk j) w595136).le
  have w728137 : ∀ (j : ℕ) (P : Fin (w922812 k s (j + 1) N) → v129527 (w080701.w702044 p) fun _ : ι => n),
      (∀ a, P a ∈ w707803 p n k r τ γ U j) →
      ∏ a, v602423 (κ := κ) (φ := Unit) (s := s) p n (P a) ∈ w271546 p (w198376 ι κ Unit n s) _ 1 (N / 4) :=
          fun j P hP => by
    rw [← map_prod, w020830]
    refine w288042 ?_ (w151550 (w348914 j) _ (w588314 hP))
    have h1 := mul_le_mul_of_nonneg_right (w094357 (s := s) hk (j + 1)) w595136.le
    have h2 := mul_le_mul (hm j) (show (k : ℝ) ≤ w443216 k by linarith) (by linarith)
        (mul_pos (w437994 hk j) w595136).le
    linarith
  have hI : w783971 p (w080701.w702044 p) n k r ≤ w271546 p _ _ 1 (k * k) := by
    rintro _ ⟨B, hB, rfl⟩
    refine w807447 (ev (w080701.w702044 p) (fun _ : κ => n) r) fun a ha =>
        w288042 ?_ (w020830.1 (w175369 a))
    exact mul_le_mul_of_nonneg_left (w606670.1 hB.2 a ha) (by linarith)
  suffices H : ∀ (j : ℕ) (i : Fin s), (i : ℕ) = j →
      ∀ P : Fin (w922812 k s (i + 1) N) → v129527 (w080701.w702044 p) fun _ : ι => n,
          (∀ a, P a ∈ w707803 p n k r τ γ U i) →
      ∀ R : v129527 (w080701.w702044 p) (w198376 ι κ Unit n s),
          R ∈ w271546 p _ _ (w502878 (w591434 κ i)) (w762717 k s (i + 1) * N) →
        R ∈ w271546 p _ _ 1 (w197929 k s (i + 1) * N) →
        (∏ a, v602423 (κ := κ) (φ := Unit) (s := s) p n (P a)) * R ∈
          w449815 p (w198376 ι κ Unit n s) N y' (w120647 κ n x i) from
    fun i P hP R h1 h2 => w876127.1 (H _ i rfl P hP R h1 h2)
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro i hij P hP R hR1 w043364
  subst hij
  have hs : 0 < s := i.pos
  have w450665 := mul_le_mul_of_nonneg_right (w420102 hk hs (show (i : ℕ) + 1 ≤ s from i.2)) w595136.le
  have w095620 := mul_le_mul_of_nonneg_right (w420102 hk hs i.2.le) w595136.le
  have hqm : w443216 k * w922812 k s (i + 1) N + w197929 k s (i + 1) * N ≤ w197929 k s i * N := by
    have := mul_le_mul_of_nonneg_left (hm i) (w898614 hk).le
    rw [w508937 i.2]
    linarith
  have w903384 : (∏ a, v602423 (κ := κ) (φ := Unit) (s := s) p n (P a)) * R ∈ w722469 p (w198376 ι κ Unit n s)
      (w080701.w702044 p) N :=
    w270500.w521463 (w294710 (w728137 i P hP) w043364) (by linarith)
  refine w039775 (w876127.2 ⟨w903384, w469651 i _ P (hm i) (fun a => (hP a).1) R hR1⟩)
      fun w hw => ?_
  obtain ⟨w024830, w618899, rfl⟩ := List.mem_map.1 hw
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 w618899
  obtain ⟨w659517, w979360⟩ := hA.1 i f (List.mem_filter.1 hf).2
  replace w659517 : (x.2.2.1 i f : ℕ) = g i := w659517
  have w239167 : g i ≤ k := w659517 ▸ Nat.lt_succ_iff.1 (x.2.2.1 i f).2
  have w257115 : (1 : ℝ) ≤ g i := Nat.one_le_cast.2 w979360
  have w698313 : (g i : ℝ) ≤ k := Nat.cast_le.2 w239167
  show _ ∈ w449815 p (w198376 ι κ Unit n s) N y' (((w489150 κ n x i ⊓ w915440 κ n i) ⊓ w493302 κ n) ⊓
    .atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (w136913 k s (i + 1) (x.2.2.1 i f) + w864701 k s)))
  rw [w454063, w454063, w454063, w659517]
  obtain ⟨Z₀, w901225⟩ : ∃ Z₀, Z₀ = w449815 p (w198376 ι κ Unit n s) N y' (w489150 κ n x i) ⊔
    w449815 p (w198376 ι κ Unit n s) N y' (w915440 κ n i) ⊔ w449815 p (w198376 ι κ Unit n s) N y'
        (w493302 κ n) ⊔
    w449815 p (w198376 ι κ Unit n s) N y'
      (.atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (w136913 k s (i + 1) (g i) + w864701 k s))) :=
          ⟨_, rfl⟩
  have w880167 : w449815 p (w198376 ι κ Unit n s) N y' (w489150 κ n x i) ≤ Z₀ :=
    w901225 ▸ le_sup_of_le_left (le_sup_of_le_left le_sup_left)
  have w459459 : w449815 p (w198376 ι κ Unit n s) N y' (w915440 κ n i) ≤ Z₀ :=
    w901225 ▸ le_sup_of_le_left (le_sup_of_le_left le_sup_right)
  have w910328 : w449815 p (w198376 ι κ Unit n s) N y' (w493302 κ n) ≤ Z₀ :=
      w901225 ▸ le_sup_of_le_left le_sup_right
  have w226452 : w449815 p (w198376 ι κ Unit n s) N y'
      (.atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (w136913 k s (i + 1) (g i) + w864701 k s))) ≤ Z₀ :=
    w901225 ▸ le_sup_right
  rw [← w901225]
  obtain ⟨Z, w512847⟩ : ∃ Z : Submodule (w080701.w702044 p) (v129527 (w080701.w702044 p) fun _ : ι => n),
      ∀ X, X ∈ Z ↔ v602423 (κ := κ) (φ := Unit) (s := s) p n X * R ∈ Z₀ :=
    ⟨Z₀.comap (LinearMap.mulRight _ R ∘ₗ (v602423 (κ := κ) (φ := Unit) (s := s) p n).toLinearMap),
        fun _ => Iff.rfl⟩
  rw [← map_prod, ← w512847]
  obtain ⟨b, hb⟩ : ∃ b, b = ⌊3 * w864701 k s * N⌋₊ + 1 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 1 + ∑ a ∈ Finset.range i, w922812 k s (a + 1) N := ⟨_, rfl⟩
  have w747348 : 3 * w864701 k s * N < b := by rw [hb]; push_cast; exact Nat.lt_floor_add_one _
  have w583709 : (b : ℝ) ≤ 3 * w864701 k s * N + 1 := by
    rw [hb]; push_cast; linarith [Nat.floor_le (show 0 ≤ 3 * w864701 k s * N by positivity)]
  have w895170 : (c : ℝ) ≤ 1 + 2 * w591178 k s i * N := by
    have h1 := mul_le_mul_of_nonneg_right (w245655 hk i.2.le) w595136.le
    have h2 := Finset.sum_le_sum fun a (_ : a ∈ Finset.range i) => hm a
    rw [Finset.sum_mul] at h1
    rw [hc]; push_cast; linarith
  have m1 : w591178 k s (i + 1) * N < w922812 k s (i + 1) N + 1 := Nat.lt_floor_add_one _
  have s1 := w421446 hk i.2
  have s2 := w437745 hk i.2
  have w233016 := mul_le_mul_of_nonneg_right s1 w595136.le
  have w482765 := mul_le_mul_of_nonneg_right s2 w595136.le
  obtain ⟨E, hE⟩ : ∃ E, w922812 k s (i + 1) N = E + b + c := by
    have : b + c ≤ w922812 k s (i + 1) N := by
      have : ((b + c : ℕ) : ℝ) ≤ w922812 k s (i + 1) N := by push_cast; linarith
      exact_mod_cast this
    exact ⟨w922812 k s (i + 1) N - (b + c), by omega⟩
  have w745764 : (w922812 k s (i + 1) N : ℝ) = E + b + c := by exact_mod_cast hE
  have w465394 : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  have w277002 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have c0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  rw [w745764, hq] at hqm
  have hle : ((Submodule.span _ {U i f} ⊔ w783971 p _ n k r ⊔ null p _ n k r τ γ U i) * w271546
      p _ _ 1 k) ^
      w922812 k s (i + 1) N ≤ Z := by
    rw [hE]
    refine v891008 (y := k * k) ?_ hI ((w467975 i).trans (w288042 w058584)) ?_ ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem, hU]
      exact w288042 (mul_le_mul_of_nonneg_right w698313 (by linarith))
          (w539713 (w020830.1 (w116464 i i.2)) _)
    · rw [Submodule.span_pow, Set.singleton_pow, Submodule.mul_le]
      intro a ha C hC
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 ha
      rw [smul_mul_assoc]
      refine Z.smul_mem t ((w512847 _).2 ?_)
      have hg : w136913 k s (i + 1) (g i) = g i *
          (w591178 k s (i + 1) - 2 * w591178 k s i - 4 * w864701 k s) - 4 * w864701 k s := by
        rw [w136913, w153652, Nat.add_sub_cancel]
        refine max_eq_right ?_
        have := le_mul_of_one_le_left (show 0 ≤
            w591178 k s (i + 1) - 2 * w591178 k s i - 4 * w864701 k s by linarith) w257115
        linarith
      have := w876127.2 (hπ i (w136913 k s (i + 1) (g i)) (g i * E) _ _ (le_max_left _ _) (by
        have h1 : (w591178 k s (i + 1) - 2 * w591178 k s i - 4 * w864701 k s) * N ≤ E := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ g i)
        rw [hg]; push_cast; linarith) (w294710 (w020830.2 hC) w043364) (by
        have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right w698313 w465394)
            (by linarith : (0 : ℝ) ≤ k)
        push_cast; linarith))
      rw [w454063] at this
      rw [hU, map_mul, ← pow_mul, map_pow, mul_assoc]
      exact sup_le w459459 w226452 this
    · rw [w783971, ← Submodule.map_pow, Submodule.mul_le]
      rintro _ ⟨B, hB, rfl⟩ C hC
      refine w807447 (ev (w080701.w702044 p) (fun _ : κ => n) r)
          (Z := Z.comap (LinearMap.mulRight _ C))
        fun a ha => (w512847 _).2 ?_
      have h1 := w910113.1 (w748184 inf_le_left b hB) a ha
      have h2 := mul_le_mul_of_nonneg_left (w606670.1 (w151550 inf_le_right b hB) a ha)
          (by linarith : (0 : ℝ) ≤ k)
      have := w876127.2 (hY i a _ _ (by linarith) (w294710 (w020830.2 hC) w043364)
          (by push_cast; linarith))
      rw [w454063] at this
      rw [LinearMap.mulRight_apply, map_mul, mul_assoc]
      exact sup_le w459459 w910328 this
    · rw [hc]
      refine w366853 (fun a => w922812 k s (a + 1) N) i _ fun j hj => ?_
      rw [← hc, Submodule.mul_le]
      intro a ha C hC
      refine w771571 (Z := Z.comap (LinearMap.mulRight _ C)) (fun P' hP' => (w512847 _).2 ?_) ha
      have hC' : C ∈ w271546 p _ _ 1 ((k * k + k) * (E + b + c)) := by
        refine w288042 ?_ hC
        have := mul_le_mul_of_nonneg_left w058584 c0
        push_cast; linarith
      obtain ⟨S, hS, hΓ⟩ := hcp i C _ _ _ (by omega) hC' (w294710 (w728137 j P' hP') w043364)
          (by linarith)
      rw [LinearMap.mulRight_apply, map_mul, map_prod, mul_comm _ (v602423 p n C), mul_assoc]
      refine (Submodule.sub_mem_iff_left _ (Z₀.sum_mem fun J w513829 => ?_)).1 (w459459 (w876127.2 hΓ))
      have hjs : j < s := hj.trans i.2
      rw [mul_left_comm]
      refine w880167 (w850691 x ⟨j, hjs⟩ hj (ih j hj ⟨j, hjs⟩ rfl P' hP' _ ?_ ?_))
      · have h1 : R ∈ w271546 p _ _ (w502878 (w591434 κ (⟨j, hjs⟩ : Fin s))) (w762717 k s (i + 1) * N) :=
            w606670.2 fun a ha =>
          (w946431 (w838972 (show (⟨j, hjs⟩ : Fin s) ≤ i from hj.le)) a).trans
              (w606670.1 hR1 a ha)
        refine w288042 ?_ (w294710 ((hS J w513829).2.2 ⟨j, hjs⟩ hj) h1)
        have := mul_le_mul_of_nonneg_right (w409546 hk (show j + 1 < i + 1 by omega) i.2) w595136.le
        show _ ≤ w762717 k s (j + 1) * N
        linarith
      · refine w288042 ?_ (w294710 (hS J w513829).2.1 w043364)
        have := mul_le_mul_of_nonneg_right (w768447 hk (show j + 1 ≤ i from hj) i.2.le) w595136.le
        show _ ≤ w197929 k s (j + 1) * N
        linarith
  exact hle (w588314 fun a => (Submodule.mem_iInf _).1 (hP a).2 f)

end w439130.w949381.w391179.Over
