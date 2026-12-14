import P.M06141
import P.M61888
import P.M37100
import P.M37811
import P.M79082

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w949381.w391179.Over
open w357961 w357961.w560388.w846893 MvPolynomial NumberField w439130.w906888
  w439130.w906888.v285448 v896959
open w357961.w560388 (w689164 w850890)

variable [v074912]

def w747698 : Prop := w609834 → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → v608917 p) (ρ : κ → MvPolynomial ι (v608917 p)) (pl : ℕ → ι) (N : ℝ),
    (∀ c, (ρ c).totalDegree ≤ k) →
    ∀ (i : Fin s) (B : v174850 (fun _ : κ => n)) (A : v129527 (w080701.w702044 p) (w198376 ι κ Unit n s)) (w231127 : ℝ),
      3 * w864701 k s * N < v957260 p 1 B → A ∈ w271546 p _ _ 1 w231127 → k * v957260 p 1 B + w231127 < N →
      w612697 p (w198376 ι κ Unit n s) N (w197712 (s := s) (k := k) n z ρ pl) (w915440 κ n i ⊓ w493302 κ n)
        (v602423 (κ := κ) (φ := Unit) (s := s) p n
          (ev (w080701.w702044 p) (fun _ : κ => n) (w345619 p n ρ) (monomial B 1)) * A)

def w072739 : Prop := w609834 → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → v608917 p) (ρ : κ → MvPolynomial ι (v608917 p)) (pl : ℕ → ι) (N : ℝ),
    ∀ (i : Fin s) (gg : ℝ) (E : ℕ) (A : v129527 (w080701.w702044 p) (w198376 ι κ Unit n s)) (w231127 : ℝ),
      0 ≤ gg → (gg + 3 * w864701 k s) * N < E → A ∈ w271546 p _ _ 1 w231127 → k * (E : ℝ) + w231127 < N →
      w612697 p (w198376 ι κ Unit n s) N (w197712 (s := s) (k := k) n z ρ pl)
        (w915440 κ n i ⊓ .atom (.t (.inl ()) {.inr (.inr (.inl (i, ())))} (gg + w864701 k s)))
        (v602423 (κ := κ) (φ := Unit) (s := s) p n (w199037 p _ _ (X (pl i))) ^ E * A)

def w635607 : Prop := w609834 → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → v608917 p) (ρ : κ → MvPolynomial ι (v608917 p)) (pl : ℕ → ι) (N : ℝ),
    ∀ (i : Fin s) (C : v129527 (w080701.w702044 p) (fun _ : ι => n))
        (A : v129527 (w080701.w702044 p) (w198376 ι κ Unit n s)) (w671894 w231127 : ℝ),
      0 < (i : ℕ) → C ∈ w271546 p _ _ 1 w671894 → A ∈ w271546 p _ _ 1 w231127 → w671894 + w231127 < N →
      ∃ S : Finset (v174850 (fun _ : ι => n)), (∀ J ∈ S, v957260 p 1 J ≤ 2 * w864701 k s * N ∧
          w402490 (κ := κ) (φ := Unit) p i (D p (w080701.w702044 p) J C) *
            ev (w080701.w702044 p) (fun _ : ι => n) (w835798 (κ := κ) (φ := Unit) (n := n) p i)
                (monomial J 1) ∈
              w271546 p _ _ 1 w671894 ∧
          ∀ i' : Fin s, i' < i → w402490 (κ := κ) (φ := Unit) p i (D p (w080701.w702044 p) J C) *
            ev (w080701.w702044 p) (fun _ : ι => n) (w835798 (κ := κ) (φ := Unit) (n := n) p i)
                (monomial J 1) ∈
              w271546 p _ _ (w502878 (w591434 κ i')) (2 * w864701 k s * N)) ∧
        w612697 p (w198376 ι κ Unit n s) N (w197712 (s := s) (k := k) n z ρ pl) (w915440 κ n i)
            (v602423 (κ := κ) (φ := Unit) (s := s) p n C * A -
          ∑ J ∈ S, w402490 (κ := κ) (φ := Unit) p i (D p (w080701.w702044 p) J C) *
            ev (w080701.w702044 p) (fun _ : ι => n) (w835798 (κ := κ) (φ := Unit) (n := n) p i)
                (monomial J 1) * A)

def w292731 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → w885911 ι κ Unit n s k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → v608917 p) (ρ : κ → MvPolynomial ι (v608917 p)) (pl : ℕ → ι)
      (g : ℕ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : v167553 ι Unit s k) (N : ℝ),
    w313708 x (fun j _ => g j) τ γ → (∀ i, (ρ i).totalDegree ≤ k) →
    v074912.sz k < p → (v074912.sz k : ℝ) ≤ N → N ^ 3 ≤ p →
    ∀ (i : Fin s) (P : Fin (w922812 k s (i + 1) N) → v129527 (w080701.w702044 p) (fun _ : ι => n)),
      (∀ a, P a ∈ w707803 p n k (w345619 p n ρ) τ γ (fun j (_ : Unit) => w199037 p _ _ (X (pl j)) ^ g j) i) →
      ∀ R : v129527 (w080701.w702044 p) (w198376 ι κ Unit n s),
          R ∈ w271546 p _ _ (w502878 (w591434 κ i)) (w762717 k s (i + 1) * N) →
        R ∈ w271546 p _ _ 1 (w197929 k s (i + 1) * N) →
        w612697 p (w198376 ι κ Unit n s) N (w197712 (s := s) (k := k) n z ρ pl) (w120647 κ n x i)
          ((∏ a, v602423 (κ := κ) (φ := Unit) (s := s) p n (P a)) * R)

def w369062 : Prop := w609834 → w933089 → w599863 → w747698 → w072739 → w635607 → w292731

def w205401 : Prop := w852828 → w609834 → w293600 v074912.w623496 →
    ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → w885911 ι κ Unit n s k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → v608917 p) (ρ : κ → MvPolynomial ι (v608917 p)) (pl : ℕ → ι)
    (x : v167553 ι Unit s k) (N : ℝ) (dp : w996845 ι s (w067630 ι n s k) → w534253 ι κ Unit s → ℝ)
    (dq : Fin s → Unit → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ eval z (ρ c) = 0) →
    v074912.sz k < p → (v074912.sz k : ℝ) ≤ N → N ^ 3 ≤ p →
    (∀ i : Fin s, dp (.inr (.inl i)) (.inr (.inr (.inl (i, ())))) = dq i ()) → w551207 x dq →
    E.w017769 (w834666 ι κ Unit n s k x) (w957111 p (w198376 ι κ Unit n s) N
        (w197712 (s := s) (k := k) n z ρ pl)) dp (1 / (v074912.sz k : ℝ)) →
    ∀ i : Fin s, w957111 p (w198376 ι κ Unit n s) N (w197712 (s := s) (k := k) n z ρ pl) (w922546 κ n i)
        (w120647 κ n x i) ≤ w769371 k s i / v074912.sz k

def w747823 : Prop := w852828 → w777653 → w609834 → w293600 v074912.w623496 → w292731 →
    w205401 → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → w885911 ι κ Unit n s k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → v608917 p) (ρ : κ → MvPolynomial ι (v608917 p)) (pl : ℕ → ι)
    (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (x : v167553 ι Unit s k) (N : ℝ)
    (dp : w996845 ι s (w067630 ι n s k) → w534253 ι κ Unit s → ℝ) (dq : Fin s → Unit → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ eval z (ρ c) = 0) →
    v074912.sz k < p → (v074912.sz k : ℝ) ≤ N → N ^ 3 ≤ p →
    (∀ i : Fin s, dp (.inr (.inl i)) (.inr (.inr (.inl (i, ())))) = dq i ()) → w551207 x dq →
    E.w017769 (w834666 ι κ Unit n s k x) (w957111 p (w198376 ι κ Unit n s) N
        (w197712 (s := s) (k := k) n z ρ pl)) dp (1 / (v074912.sz k : ℝ)) →
    w313708 x (fun j _ => g j) τ γ → w546075 p n s k z ρ pl g τ γ

def w274995 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (x : v167553 ι Unit s k),
  w184612 (w834666 ι κ Unit n s k x)

def w253373 : Prop := w631810 → ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type)
    [Fintype ι]
    [Fintype κ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k →
        w885911 ι κ Unit n s k →
  ∀ (Q : ℕ) (J : ℝ) (pl : ℕ → ι) (w : ℕ → 𝓞 F) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F) (q : ℕ)
    (y : ι → 𝓞 F) (e : ι → ℕ) (ρ : κ → MvPolynomial ι (𝓞 F)) (x : v167553 ι Unit s k),
    (((Q + 1) * v074912.sz k : ℕ) : ℝ) ≤ J → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ w j ∣ M ∧ w370835 (w j) ≤ J / 4) →
    (∀ l, e l * Real.log q ≤ τ l * J ∧ (((Q + 1) * v074912.sz k : ℕ) : ℝ) *
        (w168457 (y l) - e l * Real.log q) ≤ J) →
    (∀ i, w837088 k ((Q + 1) * v074912.sz k) J (ρ i)) → (∀ j < s, y (pl j) = w j) →
        w313708 x (fun j _ => g j) τ γ →
    w639301 (w834666 ι κ Unit n s k x) Q J q M (w825281 (s := s) (k := k) n y ρ pl)
      (w180196 (s := s) (k := k) n e pl)

end w439130.w949381.w391179.Over

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w949381.w391179.Over
open w357961 w357961.w560388.w846893 MvPolynomial NumberField w439130.w906888 w439130.w906888.v285448
open w357961.w560388 (w689164 w850890)

open w439130.w906888.v285448.w747698 in
theorem w725736 [v074912] : w747698 := by
  intro _ ι κ _ _ n s k _ _ hn hnk _ p _ z ρ pl N hρ i B A w231127 hB hA hBN
  classical
  have hk : 1 ≤ k := hn.trans_le hnk
  have hω : ∀ (T : Finset (w534253 ι κ Unit s)) l, 0 ≤ w502878 T l := fun T l => by
    unfold w502878; split_ifs <;> norm_num
  rw [← w128578 (s := s) p ρ B, w845182 _ _ A
      (fun a => w864701 k s * N < v957260 p (w502878 (w041750 κ)) a)]
  set G := ev (w080701.w702044 p) (fun _ : κ => n) (w837546 κ n p) (monomial B 1) with hG
  set σ := ev (w080701.w702044 p) (w663352 κ n) (w217279 (n := n) s p ρ) with hσ
  set y := w197712 (s := s) (k := k) n z ρ pl with hy
  have w795580 : ∀ a ∈ G.support, v957260 p (w502878 (Finset.univ : Finset (Bool × κ))) a = v957260 p 1 B :=
      fun a ha => by
    have e1 : v957260 p (1 : κ → ℝ) B = v957260 p (w502878 (Finset.univ : Finset κ)) B := by
      congr 1; funext l; simp [w502878]
    rw [e1, w862867 (p := p) (dep := w663352 κ n) (n := n) (fun _ => le_rfl) _ a,
      w862867 (p := p) (dep := fun _ : κ => n) (n := n) (fun _ => le_rfl) _ B,
          w519759 p B a ha]
  have w903384 : ∀ S : Finset (v174850 (w663352 κ n)), S ⊆ G.support →
      ∑ a ∈ S, G.coeff a • σ (monomial a 1) * A ∈ w722469 p (w198376 ι κ Unit n s) (w080701.w702044 p) N :=
    fun S hS => Submodule.sum_mem _ fun a ha => by
      have h1 := w256626 (s := s) p hn hk ρ hρ a
      rw [w795580 a (hS ha)] at h1
      have h2 := w294710 (Submodule.smul_mem _ (G.coeff a) h1) hA
      exact w516864.2 fun b hb => (w606670.1 h2 b hb).trans_lt hBN
  have hY : ∑ a ∈ G.support.filter (fun a => w864701 k s * N < v957260 p (w502878 (w041750 κ)) a),
      G.coeff a • σ (monomial a 1) * A ∈
        w084218 (w198376 ι κ Unit n s) (w080701.w702044 p) (y (.inl ()))
          (w502878 (w708541 (ι := ι) (φ := Unit) (s := s) κ)) (w864701 k s * N) := by
    have h0 : y (.inl ()) = 0 := funext fun l => Function.iterate_fixed (map_zero _) _
    rw [h0, w290997]
    refine Submodule.sum_mem _ fun a ha => ?_
    have w158765 := (Finset.mem_filter.1 ha).2
    have h1 := w778643 (s := s) p hn ρ a
    have h2 : σ (monomial a 1) ∈ w518310 p (w198376 ι κ Unit n s) (w080701.w702044 p)
        (w502878 (w708541 (ι := ι) (φ := Unit) (s := s) κ)) (w864701 k s * N) :=
      w230301.2 fun b hb => w158765.trans_le (w910113.1 h1 b hb)
    have h3 := w545178 h2 (w910113.2 fun b _ => w073840 (hω _) b : A ∈ w360719 p _ _ _ 0)
    rw [add_zero] at h3
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  have w494155 : ∀ g : ι → Fin (w067630 ι n s k + 1),
      ∑ a ∈ G.support.filter (fun a => ¬ w864701 k s * N < v957260 p (w502878 (w041750 κ)) a),
        G.coeff a • σ (monomial a 1) * A ∈
        w084218 (w198376 ι κ Unit n s) (w080701.w702044 p) (y (.inr (.inr (i, g))))
          (w502878 (w591434 (ι := ι) (φ := Unit) κ i)) (2 * w864701 k s * N) := by
    intro g
    refine Submodule.sum_mem _ fun a ha => ?_
    obtain ⟨w350689, w158765⟩ := Finset.mem_filter.1 ha
    have hsplit : v957260 p (w502878 (Finset.univ : Finset (Bool × κ))) a =
        v957260 p (w502878 (w041750 κ)) a + v957260 p (w502878 (w233569 κ)) a := by
      rw [← w406083]; congr 1; funext w910061
      rcases w910061 with ⟨b, c⟩; cases b <;> simp [w502878, w041750, w233569]
    have hE : 2 * w864701 k s * N < v957260 p (w502878 (w233569 κ)) a := by
      have := w795580 a w350689; push Not at w158765; linarith
    have h1 := w113223 (p := p) (s := s) hn z ρ pl i g a
    have h2 : σ (monomial a 1) ∈ w084218 (w198376 ι κ Unit n s) (w080701.w702044 p) (y (.inr (.inr (i, g))))
        (w502878 (w591434 (ι := ι) (φ := Unit) κ i)) (2 * w864701 k s * N) :=
      Submodule.mem_comap.2 (w230301.2 fun b hb => hE.trans_le (w910113.1 h1 b hb))
    have h3 := w270185 (hω _) h2 A
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  unfold w612697
  refine ⟨add_mem (w903384 _ (Finset.filter_subset _ _)) (w903384 _ (Finset.filter_subset _ _)), ?_⟩
  show _ ∈ w938566 p (w198376 ι κ Unit n s) N y (w915440 κ n i) ⊔ w938566 p (w198376 ι κ Unit n s) N y (w493302 κ n)
  refine Submodule.mem_sup.2 ⟨⟨_, w903384 _ (Finset.filter_subset _ _)⟩, ?_,
      ⟨_, w903384 _ (Finset.filter_subset _ _)⟩, hY, rfl⟩
  unfold w915440
  refine w010873 p _ N y _ _ (w494155 _) fun x hx => ?_
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
  exact w494155 _

open w357961.w560388.w846893.w360855 (w333856 w014659) in
theorem w255623 [v074912] : w635607 := by
  intro _h ι κ _ _ n s k _ _ hn _ _ p _ z ρ pl N i C A w671894 w231127 _ hC hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  classical
  have w352566 : v602423 (κ := κ) (φ := Unit) (s := s) p (m + 1) C =
      ∑ J ∈ (w073250 p (fun _ : ι => m + 1) (w080701.w702044 p) C).support,
        w402490 (κ := κ) (φ := Unit) p i (D p (w080701.w702044 p) J C) *
          ev (w080701.w702044 p) (fun _ : ι => m + 1) (w835798 (κ := κ) (φ := Unit) (n := m + 1) p i)
              (monomial J 1) := by
    rw [← w647922.w198601 (κ := κ) (φ := Unit) (m := m) (s := s) (p := p) C,
      ← w647922.w410994 (ι := ι) (κ := κ) (φ := Unit) (m := m) (p := p) i,
      v393700 _ _ _ (Finset.Subset.refl _)]
    exact Finset.sum_congr rfl fun J _ => by rw [w647922.w116994]
  have w795580 : ∀ J : v174850 (fun _ : ι => m + 1),
      w402490 (κ := κ) (φ := Unit) p i (D p (w080701.w702044 p) J C) *
        ev (w080701.w702044 p) (fun _ : ι => m + 1) (w835798 (κ := κ) (φ := Unit) (n := m + 1) p i)
            (monomial J 1) ∈
        w271546 p _ _ 1 w671894 := by
    intro J
    have hB := w647922.w274507 (v285448.w635607.w538545 (ι := ι) (κ := κ) (s := s)) zero_le_one
      (w647922.w145704 (p := p) i) (w780248 J hC)
    have hH := w647922.w267756 (v285448.w635607.w538545 (ι := ι) (κ := κ) (s := s))
      (w647922.w473249 (p := p) Finset.univ i) J 1
    rw [w647922.w116994, w357961.w560388.w846893.w360855.w263582] at hB
    rw [w357961.w560388.w846893.w360855.w263582] at hH
    exact w333856 (fun _ => le_rfl) (by
        simp only [Int.cast_one, one_mul, sub_add_cancel, le_refl])
      (w294710 hB hH)
  have hoff : ∀ J : v174850 (fun _ : ι => m + 1), v957260 p 1 J ≤ 2 * w864701 k s * N → ∀ i' : Fin s, i' < i →
      w402490 (κ := κ) (φ := Unit) p i (D p (w080701.w702044 p) J C) *
        ev (w080701.w702044 p) (fun _ : ι => m + 1) (w835798 (κ := κ) (φ := Unit) (n := m + 1) p i)
            (monomial J 1) ∈
        w271546 p _ _ (w502878 (w591434 κ i')) (2 * w864701 k s * N) := by
    intro J w513829 i' hi'
    have hB := w647922.w274507 (v285448.w635607.w538545 (ι := ι) (κ := κ) (s := s)) le_rfl
      (w647922.w605559 (p := p) hi') (w780248 J hC)
    have hH := w647922.w267756 (v285448.w635607.w538545 (ι := ι) (κ := κ) (s := s))
      (w647922.w473249 (p := p) (w591434 κ i') i) J 1
    rw [w647922.w116994] at hB
    exact w333856 (fun _ => le_rfl)
      (by simp only [Int.cast_zero, Int.cast_one, zero_mul, one_mul, zero_add]; exact w513829)
          (w294710 hB hH)
  refine ⟨(w073250 p (fun _ : ι => m + 1) (w080701.w702044 p) C).support.filter
      (fun J => v957260 p 1 J ≤ 2 * w864701 k s * N),
    fun J w513829 => ?_, ?_⟩
  · have hJ' := (Finset.mem_filter.1 w513829).2
    exact ⟨hJ', w795580 J, hoff J hJ'⟩
  ·
    have hsplit : v602423 (κ := κ) (φ := Unit) (s := s) p (m + 1) C * A -
        ∑ J ∈ (w073250 p (fun _ : ι => m + 1) (w080701.w702044 p) C).support.filter
            (fun J => v957260 p 1 J ≤ 2 * w864701 k s * N),
          w402490 (κ := κ) (φ := Unit) p i (D p (w080701.w702044 p) J C) *
            ev (w080701.w702044 p) (fun _ : ι => m + 1) (w835798 (κ := κ) (φ := Unit) (n := m + 1) p i)
                (monomial J 1) * A =
        ∑ J ∈ (w073250 p (fun _ : ι => m + 1) (w080701.w702044 p) C).support.filter
            (fun J => ¬ v957260 p 1 J ≤ 2 * w864701 k s * N),
          w402490 (κ := κ) (φ := Unit) p i (D p (w080701.w702044 p) J C) *
            ev (w080701.w702044 p) (fun _ : ι => m + 1) (w835798 (κ := κ) (φ := Unit) (n := m + 1) p i)
                (monomial J 1) * A := by
      rw [w352566, Finset.sum_mul, ← Finset.sum_filter_add_sum_filter_not
        (w073250 p (fun _ : ι => m + 1) (w080701.w702044 p) C).support
            (fun J => v957260 p 1 J ≤ 2 * w864701 k s * N)]
      exact add_sub_cancel_left _ _
    rw [hsplit]
    have w903384 : ∑ J ∈ (w073250 p (fun _ : ι => m + 1) (w080701.w702044 p) C).support.filter
            (fun J => ¬ v957260 p 1 J ≤ 2 * w864701 k s * N),
          w402490 (κ := κ) (φ := Unit) p i (D p (w080701.w702044 p) J C) *
            ev (w080701.w702044 p) (fun _ : ι => m + 1) (w835798 (κ := κ) (φ := Unit) (n := m + 1) p i)
                (monomial J 1) * A ∈
        w722469 p (w198376 ι κ Unit (m + 1) s) (w080701.w702044 p) N :=
      Submodule.sum_mem _ fun J _ => w516864.2 fun a ha =>
          (w606670.1 (w294710 (w795580 J) hA) a ha).trans_lt hN
    have w167635 : ∀ g : ι → Fin (w067630 ι (m + 1) s k + 1),
        ∑ J ∈ (w073250 p (fun _ : ι => m + 1) (w080701.w702044 p) C).support.filter
            (fun J => ¬ v957260 p 1 J ≤ 2 * w864701 k s * N),
          w402490 (κ := κ) (φ := Unit) p i (D p (w080701.w702044 p) J C) *
            ev (w080701.w702044 p) (fun _ : ι => m + 1) (w835798 (κ := κ) (φ := Unit) (n := m + 1) p i)
                (monomial J 1) * A ∈
        w084218 (w198376 ι κ Unit (m + 1) s) (w080701.w702044 p)
            (w197712 (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g))))
          (w502878 (w591434 κ i)) (2 * w864701 k s * N) := by
      intro g
      refine Submodule.sum_mem _ fun J w513829 => ?_
      have hJ' : 2 * w864701 k s * N < v957260 p 1 J := not_le.1 (Finset.mem_filter.1 w513829).2
      have hI := w647922.w098810 (v285448.w635607.w538545 (ι := ι) (κ := κ) (s := s))
        (v285448.w635607.w265298 (p := p) i _ (v285448.w635607.w637541 (m + 1) z ρ pl i g)) hJ'
      have := w270185 (w014659 _) hI
          (w402490 (κ := κ) (φ := Unit) p i (D p (w080701.w702044 p) J C) * A)
      convert this using 1
      ring
    refine ⟨w903384, ?_⟩
    unfold w915440
    refine v285448.w635607.w010873 _ _ (w167635 _) fun w hw => ?_
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact w167635 _

end w439130.w949381.w391179.Over

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w949381.w391179.Over
open w357961 w357961.w560388.w846893 MvPolynomial NumberField w439130.w906888 w439130.w906888.v285448
  w949381.w877358 w949381.w576900
open w357961.w560388 (w689164 w850890)

section w395860
variable {L V : Type} [DecidableEq L] {p : ℕ} [Fact p.Prime] {dep : L → ℕ} {N : ℝ}
  {y : V → L → v608917 p}

variable (p dep N y) in
private def w449815 (w : w357961.w560388.w689164 (w667447 L V)) :
    Submodule (w080701.w702044 p) (v129527 (w080701.w702044 p) dep) :=
  (w938566 p dep N y w).map (w722469 p dep (w080701.w702044 p) N).subtype

private theorem w876127 {w : w357961.w560388.w689164 (w667447 L V)} {Q : v129527 (w080701.w702044 p) dep} :
    Q ∈ w449815 p dep N y w ↔ w612697 p dep N y w Q :=
  ⟨fun ⟨x, hx, e⟩ => e ▸ ⟨x.2, hx⟩, fun ⟨h, hx⟩ => ⟨⟨Q, h⟩, hx, rfl⟩⟩

private theorem w454063 (w w' : w357961.w560388.w689164 (w667447 L V)) :
    w449815 p dep N y (w ⊓ w') = w449815 p dep N y w ⊔ w449815 p dep N y w' :=
  Submodule.map_sup _ _ _

private theorem w039775 {w : w357961.w560388.w689164 (w667447 L V)}
    {l : List (w357961.w560388.w689164 (w667447 L V))}
    {Q : v129527 (w080701.w702044 p) dep} (h : Q ∈ w449815 p dep N y w)
    (hl : ∀ x ∈ l, Q ∈ w449815 p dep N y x) :
    Q ∈ w449815 p dep N y (.v350108 w l) := by
  induction l with
  | nil => exact h
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := w876127.1 (hl x List.mem_cons_self)
    obtain ⟨h0, h3⟩ := w876127.1 (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
    exact w876127.2 ⟨h1, h2, h3⟩

private theorem w129674 {v : V} {T : Finset L} {θ : ℝ} {Q : v129527 (w080701.w702044 p) dep}
    (h : Q ∈ w722469 p dep (w080701.w702044 p) N)
    (hQ : Q ∈ w084218 dep (w080701.w702044 p) (y v) (w502878 T) (θ * N)) :
    Q ∈ w449815 p dep N y (.atom (.t v T θ)) :=
  w876127.2 ⟨h, hQ⟩
end w395860

private theorem w053212 {L : Type} {dep : L → ℕ} {p : ℕ} [Fact p.Prime]
    (y : w300491 p L (w080701.w702044 p)) (l : L)
    (h : 0 < dep l) : v159054 dep (w080701.w702044 p) y (X (w057773 l h)) =
        C ((y l).coeff 0) + X (w057773 l h) := by
  rw [v159054, ev, aeval_X]
  show ((w300491.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) dep) y + w317477 p dep (w080701.w702044 p) :
      w300491 p L _) l).coeff 0 = _
  rw [Pi.add_apply, WittVector.add_coeff_zero, w390454 l h]
  rfl

private theorem w337267 {p : ℕ} [Fact p.Prime] {w : v608917 p}
    (hw : WittVector.frobenius w = w) (j : ℕ) :
    w.coeff 0 ^ p ^ j = w.coeff 0 := by
  induction j with
  | zero => rw [pow_zero, pow_one]
  | succ j ih => rw [pow_succ, pow_mul, ih, ← WittVector.coeff_frobenius_charP, hw]

theorem w418795 [v074912] : w072739 := by
  intro _ ι κ _ _ n s k _ _ hn hnk _ p _ z ρ pl N i gg E A w231127 _ hE hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : (1 : ℝ) ≤ k := Nat.one_le_cast.2 (by omega)
  have hm0 : 0 < w198376 ι κ Unit (m + 1) s (.inl (pl i)) := Nat.succ_pos m
  have h0 : 0 < w198376 ι κ Unit (m + 1) s (.inr (.inr (.inl (i, ())))) := Nat.one_pos
  have w094317 : v602423 (κ := κ) (φ := Unit) (s := s) p (m + 1) (w199037 p _ _ (X (pl i))) =
      X (w057773 _ hm0) ^ p ^ m := by
    rw [w199037, aeval_X, map_pow, w390454 (pl i) (Nat.succ_pos m), Nat.add_sub_cancel]
    exact congrArg (· ^ p ^ m) (rename_X _ _)
  rw [w094317]
  have w116464 := fun ω j => w382667 (p := p) (K := w080701.w702044 p) (ω := ω) hm0 rfl j
  have w442854 := fun ω j => w382667 (p := p) (K := w080701.w702044 p) (ω := ω) (m := 0) h0 rfl j
  simp only [pow_zero, pow_one] at w442854
  have w155840 : (X (w057773 _ h0) : v129527 (w080701.w702044 p) (w198376 ι κ Unit (m + 1) s)) ∈ w271546 p _ _ 1 k := by
    have := w270500.w123060 (w442854 1 1)
    rw [pow_one] at this
    exact w288042 (by simpa using hk) this
  have w235958 : (X (w057773 _ hm0) ^ p ^ m : v129527 (w080701.w702044 p) (w198376 ι κ Unit (m + 1) s)) ∈ w271546 p _ _
      1 k := by
    have := w270500.w123060 (w116464 1 1)
    rw [pow_one] at this
    exact w288042 (by simpa using hk) this
  have iU : ∀ g : ι → Fin (w067630 ι (m + 1) s k + 1), v159054 (w198376 ι κ Unit (m + 1) s) (w080701.w702044 p)
      (w197712 (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g))))
      (X (w057773 _ hm0) ^ p ^ m - X (w057773 _ h0)) ∈ w360719 p _ _ (w502878 (w591434 κ i)) 1 := fun g => by
    have w220987 : w197712 (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g))) (.inl (pl i)) =
        ((g (pl i) : ℕ) : v608917 p) := by
      show (⇑WittVector.frobenius)^[m + 1 - (m + 1)] _ = _
      rw [Nat.sub_self]
      rfl
    have w917920 : w197712 (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g)))
        (.inr (.inr (.inl (i, ())))) =
        ((g (pl i) : ℕ) : v608917 p) :=
      Function.iterate_fixed (map_natCast _ _) _
    have hw : WittVector.frobenius ((g (pl i) : ℕ) : v608917 p) = ((g (pl i) : ℕ) : v608917 p) :=
        map_natCast _ _
    rw [map_sub, map_pow, w053212, w053212, w220987, w917920, add_pow_char_pow, ← map_pow,
        w337267 hw,
      add_sub_add_left_eq_sub]
    have h1 := w270500.w215250 (w116464 (w502878 (w591434 κ i)) 1)
    have h2 := w270500.w215250 (w442854 (w502878 (w591434 κ i)) 1)
    rw [pow_one, Nat.cast_one, one_mul, w502878, ite_eq_left (by simp [w591434])] at h1 h2
    exact Submodule.sub_mem _ h1 h2
  have w253539 : w197712 (s := s) (k := k) (m + 1) z ρ pl (.inl ()) = 0 :=
    funext fun _ => Function.iterate_fixed (map_zero _) _
  generalize (X (w057773 _ hm0) ^ p ^ m : v129527 (w080701.w702044 p) (w198376 ι κ Unit (m + 1) s)) =
      U at w235958 iU ⊢
  generalize (X (w057773 _ h0) : v129527 (w080701.w702044 p) (w198376 ι κ Unit (m + 1) s)) = π at w442854 w155840 iU ⊢
  refine w876127.1 ?_
  have w094317 : U ^ E = (π + (U - π)) ^ E := by rw [add_sub_cancel]
  rw [w454063, w094317, add_pow, Finset.sum_mul]
  refine Submodule.sum_mem _ fun j hj => ?_
  have w618255 : j ≤ E := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [mul_right_comm, ← nsmul_eq_mul']
  refine nsmul_mem ?_ _
  have w903384 : π ^ j * (U - π) ^ (E - j) * A ∈ w722469 p (w198376 ι κ Unit (m + 1) s) (w080701.w702044 p) N :=
    w270500.w521463 (w294710 (w294710 (w539713 w155840 j)
        (w539713 (Submodule.sub_mem _ w235958 w155840) _)) hA) (by
      rw [Nat.cast_sub w618255]
      linarith)
  by_cases hj' : (gg + w864701 k s) * N < j
  · refine Submodule.mem_sup_right (w129674 w903384 ?_)
    rw [w253539, w290997, mul_assoc]
    refine w270500.w451970 (w270500.w014659 _)
      (w270500.w778541 (w270500.w215250 (w442854 _ j)) ?_) _
    rwa [w502878, ite_eq_left (Finset.mem_singleton_self _), mul_one]
  · have w623496 : ∀ g, π ^ j * (U - π) ^ (E - j) * A ∈ w449815 p _ N
        (w197712 (s := s) (k := k) (m + 1) z ρ pl)
        (.atom (.t (.inr (.inr (i, g))) (w591434 κ i) (2 * w864701 k s))) := fun g =>
      w129674 w903384 (w260367 (w270500.w014659 _) (iU g) (by
        rw [Nat.cast_sub w618255]
        linarith) _ _)
    refine Submodule.mem_sup_left (w039775 (w623496 _) fun w hw => ?_)
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact w623496 _

end w439130.w949381.w391179.Over

end

end
