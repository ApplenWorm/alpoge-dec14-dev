module
public import P.M69832
public import P.M54617
public import P.M49809
public import P.M35996
public import P.M88644

@[expose] public section

noncomputable section

namespace w439130.w611278.w808686

open MvPolynomial w439130.V.w618655 w439130.w364882 w439130.v587466 w439130.w056416 w439130.w611278 Fintype
open scoped Nat

variable {g : ℕ}

private theorem w175792 {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : v992012 g P) :
    v992012 g' P :=
  (w951798 σ σ g g' P P).1 h hP

private theorem w359892 {σ : Type} (g : ℕ) : v992012 g (1 : MvPolynomial σ ℤ) := by
  simpa using (w951798 σ σ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)

private theorem w721162 {ι : Type} {m : ℕ} (γ : Fin m → ι) :
    v992012 m (∏ i, X (γ i) : MvPolynomial ι ℤ) := by
  have hX := (w951798 ι ι 1 1 0 0).2.2.1
  have := ((w951798 ι (Fin m) 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ (fun i => X (γ i))
    fun i _ => hX (γ i)).2
  simpa using this

private theorem w970770 {Λ : Type} {wt : Λ → ℕ} {g : ℕ} {P : MvPolynomial Λ ℤ} (hP : v992012 g P)
    (d : ℕ) : v992012 g (weightedHomogeneousComponent wt d P) := by
  classical
  have hsub : (weightedHomogeneousComponent wt d P).support ⊆ P.support := by
    rw [support_weightedHomogeneousComponent]
    exact Finset.filter_subset _ _
  refine ⟨(totalDegree_le_of_support_subset hsub).trans hP.1, le_trans ?_ hP.2⟩
  calc ∑ a ∈ (weightedHomogeneousComponent wt d P).support,
        ((weightedHomogeneousComponent wt d P).coeff a).natAbs
      = ∑ a ∈ (weightedHomogeneousComponent wt d P).support, (P.coeff a).natAbs := by
        refine Finset.sum_congr rfl fun a ha => ?_
        have ha' := ha
        rw [support_weightedHomogeneousComponent, Finset.mem_filter] at ha'
        simp [coeff_weightedHomogeneousComponent, ha'.2]
    _ ≤ _ := Finset.sum_le_sum_of_subset hsub

private theorem w968506 {K τ : Type} [Field K] {y₀ : τ → K} {g g' : ℕ} (h : g ≤ g') {z : K}
    (hz : w854558 g y₀ z) : w854558 g' y₀ z := by
  obtain ⟨P, hP0, hP, hPz⟩ := hz
  exact ⟨P, hP0, w175792 h hP, hPz⟩

private theorem w722959 {G : ℕ → ℕ} (w890316 : v074912.v801307 G) (E : w198150) {Λ : Type} (x : Λ → E.K)
    {g : ℕ} (hx : ∀ l, w854558 g E.y (x l)) {P : MvPolynomial Λ ℤ} (hP : v992012 g P) :
    w854558 (G g) E.y (aeval x P) :=
  (w890316 E g Λ).1 x _ hx ⟨P, 1, hP, w359892 g, by simp, by simp⟩

private theorem w164973 {Λ K : Type} [Field K] [CharZero K] (N : ℕ) (x : Λ → K)
    (P : MvPolynomial Λ ℤ) : aeval x P ∈ w116803 N x := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [intCast_mem]
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p l hp =>
    rw [map_mul, aeval_X]
    exact mul_mem hp (Subring.subset_closure (Set.mem_insert_of_mem _ ⟨l, rfl⟩))

private theorem w576932 {A θ : Type} [CommRing A] [Fintype θ] (t : θ → A)
    (w477261 : Ideal.span (Set.range t) = ⊤) (n : ℕ) : ∃ u : θ → A, ∑ a, u a * t a ^ n = 1 := by
  have h1 : Ideal.span (Set.range fun a => t a ^ n) = ⊤ := by
    rw [← Ideal.span_pow_eq_top _ w477261 n, ← Set.range_comp]
    rfl
  exact Ideal.mem_span_range_iff_exists_fun.1 (h1 ▸ Submodule.mem_top)


theorem w464809 {R K Λ ι κ : Type} [CommRing R] [Field K] [CharZero K] [Algebra R K] [Fintype Λ] [Fintype ι] [Fintype κ]
    (hinj : Function.Injective (algebraMap R K)) (w : Λ → R)
    (hw : Function.Surjective (aeval w : MvPolynomial Λ ℤ →ₐ[ℤ] R)) (y : ι → K) (hy : ∀ a, y a ≠ 0)
    {G : ℕ → ℕ} (hG : w767388 G) (hA : w247482 G) {s : ℕ}
    (w240261 : w786004 s (Sum.elim (fun l => algebraMap R K (w l)) y)) (hκ : Fintype.card κ ≤ s)
    (H : κ → MvPolynomial Λ ℤ) (hH : ∀ i, v992012 s (H i)) (w152520 : ∀ i, aeval w (H i) ≠ 0)
    {N : ℕ} (w595136 : 0 < N) (hN : (G^[25] s)! ∣ N) (D : κ → R) (hD : ∀ i, D i = (N : R) * aeval w (H i))
    (wt : Λ → ℕ) (hwt : ∀ l, wt l ≤ s)
    (hgr : ∀ F : MvPolynomial Λ ℤ, aeval w F = 0 → ∀ d, aeval w (weightedHomogeneousComponent wt d F) = 0)
    (σ : K →+* K) (w688636 : ∀ l, σ (algebraMap R K (w l)) = 2 ^ wt l * algebraMap R K (w l))
    (w180603 : ∀ a, σ (y a) = y a)
    {θ : Type} [Fintype θ] (t : θ → Λ) (ht : ∀ a, wt (t a) = 1)
    (w477261 : ∀ i, Ideal.span (Set.range fun a => algebraMap R (v108557 K (D i)) (w (t a))) = ⊤) (m : ℕ)
    (hm : m ≤ G^[21] s) (hp : ∀ i, Module.Projective (v108557 K (D i)) (w189907 (v108557 K (D i)) y m)) :
    ∃ (L d : ℕ) (V : Fin L → (Fin m → ι) → MvPolynomial Λ ℤ)
      (l : ∀ i, Fin L → w189907 (v108557 K (D i)) y m →ₗ[v108557 K (D i)] v108557 K (D i)),
      L ≤ G^[40] s ∧ d ≤ G^[40] s ∧ (∀ j γ, v992012 (G^[40] s) (V j γ) ∧ (V j γ).IsWeightedHomogeneous wt d) ∧
      (∀ i j γ, l i j ⟨w383236 y γ, w378628 _ _ _⟩ = algebraMap R (v108557 K (D i)) (aeval w (V j γ))) ∧
      ∀ i, ∃ t' : Fin L → w189907 (v108557 K (D i)) y m, ∀ u, u = ∑ j, l i j u • t' j := by
  classical
  obtain ⟨⟨⟨-, w890316, -⟩, -⟩, -, ⟨-, -, w537813, -⟩⟩ := hA
  obtain ⟨τ, _, y₀, h₀, w520223, hcard, hsz'⟩ := w240261
  let E : w198150 := w198150.mk K τ y₀ h₀
  set x : Λ → K := fun l => algebraMap R K (w l) with w099048
  have hx : ∀ P : MvPolynomial Λ ℤ, algebraMap R K (aeval w P) = aeval x P := fun P =>
    (aeval_algebraMap_apply K w P).symm
  have hxs : ∀ l, w854558 s y₀ (x l) := fun l => hsz' (Sum.inl l)
  have w336925 : ∀ a, w854558 s y₀ (y a) := fun a => hsz' (Sum.inr a)
  have w481434 : Fintype.card Λ ≤ s := by rw [Fintype.card_sum] at hcard; omega
  have w788139 : Fintype.card ι ≤ s := by rw [Fintype.card_sum] at hcard; omega
  have it : ∀ n, G (G^[n] s) = G^[n + 1] s := fun n => (Function.iterate_succ_apply' G n s).symm
  have up : ∀ {i j : ℕ} {z : ℕ}, z ≤ G^[i] s → i ≤ j → z ≤ G^[j] s := fun hz hij => hG.up hz hij
  have hs : ∀ n, s ≤ G^[n] s := fun n => hG.w016201 n s
  have hmono : ∀ γ : Fin m → ι, w854558 (G^[22] s) y₀ (w383236 y γ) := by
    intro γ
    rw [← it 21]
    exact (w890316 E (G^[21] s) ι).1 y _ (fun a => w968506 (hs 21) (w336925 a))
      ⟨∏ i, X (γ i), 1, w175792 hm (w721162 γ), w359892 _, by simp,
        by simp [w383236, map_prod]⟩
  have w275217 : Fintype.card (Fin m → ι) ≤ G^[22] s := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact hG.v049081 (w788139.trans (hs 21)) hm
  have hfx : ∀ n, E.w889322 (G^[n] s) x := fun n =>
    ⟨w520223.trans (hs n), w481434.trans (hs n), fun l => w968506 (hs n) (hxs l)⟩
  let v₁ : (Fin m → ι) × Unit → K := fun p => w383236 y p.1
  have w269292 : E.w889322 (G^[22] s) v₁ :=
    ⟨w520223.trans (hs 22), by simpa [Fintype.card_prod] using w275217, fun p => hmono p.1⟩
  obtain ⟨b₁, w558400, w580811, w495542⟩ := w537813 E (G^[22] s) Λ (Fin m → ι) Unit x v₁ (hfx 22) w269292 w275217
  have w104048 : ∀ i j, v992012 (G^[23] s) (b₁ i j) := fun i j => by rw [← it 22]; exact w558400 i j
  let v₂ : (Fin m → ι) × Fin (G (G^[22] s)) → K := fun p => aeval x (b₁ p.2 p.1)
  have w033653 : E.w889322 (G^[24] s) v₂ := by
    refine ⟨w520223.trans (hs 24), ?_, fun p => ?_⟩
    · rw [Fintype.card_prod, Fintype.card_fin, it 22]
      exact hG.v904578 (up w275217 (by norm_num)) le_rfl
    · rw [← it 23]
      exact w722959 w890316 E x (fun l => w968506 (hs 23) (hxs l)) (w104048 _ _)
  obtain ⟨c, w536415, w651618, w742930⟩ :=
    w537813 E (G^[24] s) Λ (Fin m → ι) (Fin (G (G^[22] s))) x v₂ (hfx 24) w033653 (up w275217 (by norm_num))
  have w557081 : ∀ i j, v992012 (G^[25] s) (c i j) := fun i j => by rw [← it 24]; exact w536415 i j
  have hR : ∀ (N : ℕ) (r : R), algebraMap R K r ∈ w116803 N x := fun N r => by
    obtain ⟨P, rfl⟩ := hw r
    rw [hx]
    exact w164973 N x P
  have w733299 : ∀ j, w405588 R y m fun γ => aeval x (c j γ) := by
    intro j b hb
    obtain ⟨z, hz⟩ := w495542 (G (G^[22] s))! (Nat.factorial_ne_zero _) dvd_rfl
      (fun γ => ⟨_, hR _ (b γ)⟩) (fun _ => by simpa [v₁] using hb)
    calc ∑ γ, algebraMap R K (b γ) * aeval x (c j γ)
        = ∑ γ, (∑ k, (z k : K) * aeval x (b₁ k γ)) * aeval x (c j γ) :=
          Finset.sum_congr rfl fun γ _ => by rw [← hz γ]
      _ = ∑ k, (z k : K) * ∑ γ, aeval x (c j γ) * v₂ (γ, k) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun γ _ => by ring
      _ = 0 := by simp only [w651618 j, mul_zero, Finset.sum_const_zero]
  set D₀ := s * G^[25] s + 1 with w341762
  let T := Fin (G (G^[24] s)) × Fin D₀ × Set.range t
  let w657451 : T → (Fin m → ι) → MvPolynomial Λ ℤ := fun q γ =>
    X (q.2.2 : Λ) ^ (D₀ - q.2.1) * weightedHomogeneousComponent wt q.2.1 (c q.1 γ)
  let eT := Fintype.equivFin T
  let V : Fin (Fintype.card T) → (Fin m → ι) → MvPolynomial Λ ℤ := fun j => w657451 (eT.symm j)
  have w965018 : ∀ j, w405588 R y m fun γ => algebraMap R K (aeval w (V j γ)) := by
    intro j
    have := (w586205 hw σ w688636 w180603 (w733299 (eT.symm j).1) (eT.symm j).2.1).v305283
      (x (eT.symm j).2.2 ^ (D₀ - (eT.symm j).2.1))
    simpa [hx, V, w657451] using this
  have w554030 : ∀ j γ, aeval x (c j γ) = ∑ d' : Fin D₀, aeval x (weightedHomogeneousComponent wt d' (c j γ)) := by
    intro j γ
    rw [← map_sum, Fin.sum_univ_eq_sum_range (fun d => weightedHomogeneousComponent wt d (c j γ)) D₀,
      w304928 _ fun a ha => ?_]
    have := w569981 hwt ha
    have h2 := Nat.mul_le_mul_left s (w557081 j γ).1
    omega
  have hD0 : ∀ i, D i ≠ 0 := by
    intro i h0
    have := congrArg (algebraMap R K) (hD i)
    rw [h0, map_zero, map_mul, map_natCast, hx] at this
    have hHK : aeval x (H i) ≠ 0 := by rw [← hx]; exact fun h => w152520 i (hinj (by rw [h, map_zero]))
    exact mul_ne_zero (by exact_mod_cast w595136.ne') hHK this.symm
  have hgen : ∀ i, ∀ a : (Fin m → ι) → v108557 K (D i), (∀ b : (Fin m → ι) → v108557 K (D i),
      ∑ γ, (b γ : K) * w383236 y γ = 0 → ∑ γ, (b γ : K) * a γ = 0) →
      ∃ z : Fin (Fintype.card T) → v108557 K (D i), ∀ γ,
        (a γ : K) = ∑ j, (z j : K) * algebraMap R K (aeval w (V j γ)) := by
    intro i a ha
    have w730030 : algebraMap R K (D i) = (N : K) * aeval x (H i) := by rw [hD, map_mul, map_natCast, hx]
    have hHK : aeval x (H i) ≠ 0 := by rw [← hx]; exact fun h => w152520 i (hinj (by rw [h, map_zero]))
    have w076243 : (N : K) ≠ 0 := by exact_mod_cast w595136.ne'
    have w219030 : (algebraMap R K (D i))⁻¹ ∈ v108557 K (D i) := Algebra.subset_adjoin rfl
    have w141814 : (N : K)⁻¹ ∈ v108557 K (D i) := by
      have e : (N : K)⁻¹ = aeval x (H i) * (algebraMap R K (D i))⁻¹ := by
        rw [w730030]; field_simp
      rw [e, ← hx]
      exact mul_mem (Subalgebra.algebraMap_mem _ _) w219030
    have w723362 : (aeval x (H i))⁻¹ ∈ v108557 K (D i) := by
      have e : (aeval x (H i))⁻¹ = (N : K) * (algebraMap R K (D i))⁻¹ := by
        rw [w730030]; field_simp
      rw [e]
      exact mul_mem (natCast_mem _ N) w219030
    have hle : ∀ z ∈ w116803 N x, z ∈ v108557 K (D i) := by
      intro z hz
      refine (Subring.closure_le (t := (v108557 K (D i)).toSubring)).2 ?_ hz
      rintro _ (rfl | ⟨l, rfl⟩)
      · exact w141814
      · exact Subalgebra.algebraMap_mem _ (w l)
    have hcoe : ∀ r : R, ((algebraMap R (v108557 K (D i)) r : v108557 K (D i)) : K) = algebraMap R K r := fun r => rfl
    have h1 : ∀ k, ∑ γ, (a γ : K) * v₂ (γ, k) = 0 := by
      intro k
      have := ha (fun γ => algebraMap R _ (aeval w (b₁ k γ))) (by
        simp only [hcoe, hx]
        exact w580811 k ())
      rw [← this]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [hcoe, hx, mul_comm]
    obtain ⟨e, r, hr⟩ := w808599 hinj (hD0 i) a
    have ha' : ∀ γ, (N : K)⁻¹ ^ e * algebraMap R K (r γ) ∈ w116803 N x := fun γ =>
      mul_mem (pow_mem (Subring.subset_closure (Set.mem_insert _ _)) e) (hR N (r γ))
    have w107972 : ∀ γ, (N : K)⁻¹ ^ e * algebraMap R K (r γ) = aeval x (H i) ^ e * a γ := fun γ => by
      rw [hr, w730030, mul_pow, ← mul_assoc, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ w076243, one_pow, one_mul]
    obtain ⟨z, hz⟩ := w742930 N w595136.ne' (by rw [it 24]; exact hN) (fun γ => ⟨_, ha' γ⟩) (fun k => by
      simp only [w107972]
      simp_rw [mul_assoc, ← Finset.mul_sum, h1 k, mul_zero])
    have w487726 : Ideal.span (Set.range fun l : Set.range t => algebraMap R (v108557 K (D i)) (w l)) = ⊤ := by
      rw [← w477261 i]
      congr 1
      ext u
      constructor
      · rintro ⟨⟨_, a₀, rfl⟩, rfl⟩
        exact ⟨a₀, rfl⟩
      · rintro ⟨a₀, rfl⟩
        exact ⟨⟨_, a₀, rfl⟩, rfl⟩
    choose u hu using fun d' : Fin D₀ => w576932 _ w487726 (D₀ - d')
    have hu' : ∀ d' : Fin D₀, ∑ l : Set.range t, (u d' l : K) * x l ^ (D₀ - d') = 1 := fun d' => by
      simpa using congrArg Subtype.val (hu d')
    let w373547 : T → v108557 K (D i) := fun q =>
      (⟨_, w723362⟩ : v108557 K (D i)) ^ e * ⟨z q.1, hle _ (z q.1).2⟩ * u q.2.1 q.2.2
    refine ⟨fun j => w373547 (eT.symm j), fun γ => ?_⟩
    have key : (a γ : K) = (aeval x (H i))⁻¹ ^ e * ∑ j, (z j : K) * ∑ d' : Fin D₀,
        aeval x (weightedHomogeneousComponent wt d' (c j γ)) * ∑ l : Set.range t, (u d' l : K) * x l ^ (D₀ - d') := by
      simp_rw [hu', mul_one, ← w554030, ← hz γ]
      change _ = _ * ((N : K)⁻¹ ^ e * algebraMap R K (r γ))
      rw [w107972, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hHK, one_pow, one_mul]
    calc (a γ : K) = _ := key
      _ = ∑ q : Fin (G (G^[24] s)) × Fin D₀ × Set.range t, (w373547 q : K) * algebraMap R K (aeval w (w657451 q γ)) := by
        simp only [hx, w657451, w373547]
        simp_rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun d' _ => Finset.sum_congr rfl fun l _ => ?_
        push_cast
        simp only [map_mul, map_pow, aeval_X]
        ring
      _ = _ := (Equiv.sum_comp eT.symm _).symm
  choose l hl hsplit using fun i => by
    haveI := hp i
    exact w003093 hinj (hD0 i) (fun j γ => aeval w (V j γ)) w965018 (hgen i)
  have w889434 : D₀ ≤ G^[27] s := by
    have h1 : s * G^[25] s ≤ G^[26] s := hG.v904578 (hs 25) le_rfl
    have h2 : 1 ≤ G^[26] s := by have := hG.w877084 26 s; omega
    exact hG.v707039 h1 h2
  have w990578 : Fintype.card T ≤ G^[29] s := by
    have hθ : Fintype.card (Set.range t) ≤ s :=
      (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans w481434
    show Fintype.card (Fin (G (G^[24] s)) × Fin D₀ × Set.range t) ≤ _
    simp only [Fintype.card_prod, Fintype.card_fin]
    rw [it 24]
    have h3 : D₀ * Fintype.card (Set.range t) ≤ G^[28] s := hG.v904578 w889434 (hθ.trans (hs 27))
    exact hG.v904578 (hG.w324033 (by norm_num) le_rfl) h3
  refine ⟨Fintype.card T, D₀, V, l, up w990578 (by norm_num), up w889434 (by norm_num), fun j γ => ⟨?_, ?_⟩, hl,
    hsplit⟩
  · have w123109 := (w951798 Λ Λ 1 1 (X ((eT.symm j).2.2 : Λ)) 0).2.2.2.2.2.2.2.1
      ((w951798 Λ Λ 1 1 0 0).2.2.1 _) (D₀ - (eT.symm j).2.1)
    have hmul := (w951798 Λ Λ ((D₀ - (eT.symm j).2.1) * 1) (G^[25] s) (X ((eT.symm j).2.2 : Λ) ^
      (D₀ - (eT.symm j).2.1))
      (weightedHomogeneousComponent wt (eT.symm j).2.1 (c (eT.symm j).1 γ))).2.2.2.2.2.2.1 w123109
      (w970770 (wt := wt) (w557081 (eT.symm j).1 γ) (eT.symm j).2.1)
    refine w175792 ?_ hmul
    have h4 : (D₀ - (eT.symm j).2.1) * 1 ≤ G^[27] s := by rw [mul_one]; exact (Nat.sub_le _ _).trans w889434
    exact up (hG.v707039 h4 (hG.w324033 (by norm_num) le_rfl)) (by norm_num)
  · obtain ⟨a₀, ha₀⟩ := (eT.symm j).2.2.2
    have hX := ((isWeightedHomogeneous_X (R := ℤ) wt ((eT.symm j).2.2 : Λ)).pow (D₀ - (eT.symm j).2.1)).mul
      (weightedHomogeneousComponent_isWeightedHomogeneous ((eT.symm j).2.1 : ℕ) (c (eT.symm j).1 γ))
    convert hX using 1
    rw [← ha₀, ht, smul_eq_mul, mul_one]
    have := (eT.symm j).2.1.2
    omega

end w439130.w611278.w808686
