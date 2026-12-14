import Mathlib

namespace w947660

theorem w958088 {k : Type*} [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (D : Derivation k S S) {G : Set S} {T : Ideal S} (w232560 : Ideal.span G ≤ T)
    (hD : ∀ g ∈ G, D g ∈ T) {x : S} (hx : x ∈ Ideal.span G) : D x ∈ T := by
  induction hx using Submodule.span_induction with
  | mem g hg => exact hD g hg
  | zero => simp
  | add a b _ _ iha ihb => simpa using Submodule.add_mem T iha ihb
  | smul a b hb ihb =>
      have hb' : b ∈ T := w232560 hb
      have hD' : D (a • b) = a • D b + b • D a := by
        rw [smul_eq_mul, D.leibniz]
      rw [hD', smul_eq_mul, smul_eq_mul]
      exact Submodule.add_mem T (Ideal.mul_mem_left T a ihb) (Ideal.mul_mem_right (D a) T hb')

def w516337 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (J : Ideal S) : Ideal S :=
  J ⊔ Ideal.span {x : S | ∃ D : Derivation k S S, ∃ y ∈ J, D y = x}

private theorem w717238 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (J : Ideal S) :
    w516337 k J = J ⊔ Ideal.span {x : S | ∃ D : Derivation k S S, ∃ y ∈ J, D y = x} := rfl

theorem w359464 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (J : Ideal S) : J ≤ w516337 k J := by
  rw [w717238]
  exact le_sup_left

theorem w441353 (k : Type*) [CommRing k] {S : Type*} [CommRing S]
    [Algebra k S] (J : Ideal S) (D : Derivation k S S) {x : S} (hx : x ∈ J) :
    D x ∈ w516337 k J := by
  rw [w717238]
  exact Submodule.mem_sup_right (Ideal.subset_span ⟨D, x, hx, rfl⟩)

theorem w965287 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (J K : Ideal S) :
    w516337 k J ≤ K ↔ J ≤ K ∧ ∀ D : Derivation k S S, ∀ x ∈ J, D x ∈ K := by
  rw [w717238, sup_le_iff, Ideal.span_le]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun D x hx => h2 ⟨D, x, hx, rfl⟩⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rintro x ⟨D, y, hy, rfl⟩
    exact h2 D y hy

theorem w458067 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S] :
    Monotone (w516337 k : Ideal S → Ideal S) := by
  intro I J h
  rw [w965287]
  exact ⟨h.trans (w359464 k J), fun D x hx => w441353 k J D (h hx)⟩

theorem w338161 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    {I J : Ideal S} (h : I ≤ J) : w516337 k I ≤ w516337 k J :=
  w458067 k h

theorem w744228 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S] :
    w516337 k (⊤ : Ideal S) = ⊤ :=
  eq_top_iff.mpr (w359464 k ⊤)

theorem w931911 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S] :
    w516337 k (⊥ : Ideal S) = ⊥ := by
  refine le_antisymm ?_ bot_le
  rw [w965287]
  refine ⟨le_rfl, fun D x hx => ?_⟩
  rw [Ideal.mem_bot] at hx
  subst hx
  simp

theorem w458057 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (I J : Ideal S) : w516337 k (I ⊔ J) = w516337 k I ⊔ w516337 k J := by
  refine le_antisymm ?_ (sup_le (w458067 k le_sup_left) (w458067 k le_sup_right))
  rw [w965287]
  refine ⟨sup_le_sup (w359464 k I) (w359464 k J), ?_⟩
  intro D x hx
  rw [Submodule.mem_sup] at hx
  obtain ⟨y, hy, z, hz, rfl⟩ := hx
  simp only [map_add]
  exact Submodule.add_mem _
    (Submodule.mem_sup_left (w441353 k I D hy))
    (Submodule.mem_sup_right (w441353 k J D hz))

theorem w804062 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    {ι : Sort*} (J : ι → Ideal S) :
    w516337 k (⨆ i, J i) ≤ ⨆ i, w516337 k (J i) := by
  have w477261 : (⨆ i, J i) = Ideal.span (⋃ i, (J i : Set S)) := Submodule.iSup_eq_span J
  have hle : (⨆ i, J i) ≤ ⨆ i, w516337 k (J i) :=
    iSup_le fun i => (w359464 k (J i)).trans (le_iSup (fun j => w516337 k (J j)) i)
  rw [w965287]
  refine ⟨hle, ?_⟩
  intro D x hx
  rw [w477261] at hx
  refine w958088 D ?_ ?_ hx
  · rw [← w477261]
    exact hle
  · intro g hg
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hg
    have hi' : g ∈ J i := hi
    exact le_iSup (fun j => w516337 k (J j)) i
      (w441353 k (J i) D hi')

theorem w056323 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (G : Set S) :
    w516337 k (Ideal.span G) =
      Ideal.span G ⊔ Ideal.span {x : S | ∃ D : Derivation k S S, ∃ g ∈ G, D g = x} := by
  refine le_antisymm ?_ ?_
  · rw [w965287]
    refine ⟨le_sup_left, fun D x hx => ?_⟩
    refine w958088 D le_sup_left ?_ hx
    intro g hg
    exact Submodule.mem_sup_right (Ideal.subset_span ⟨D, g, hg, rfl⟩)
  · refine sup_le (w359464 k _) ?_
    rw [Ideal.span_le]
    rintro x ⟨D, g, hg, rfl⟩
    exact w441353 k _ D (Ideal.subset_span hg)

private theorem w148263 {k : Type*} [CommRing k] {S : Type*} [CommRing S]
    [Algebra k S] (w447535 : Set (Derivation k S S)) (J K : Ideal S)
    (h : ∀ D ∈ w447535, ∀ x ∈ J, D x ∈ K) {D : Derivation k S S}
    (w971667 : D ∈ Submodule.span S w447535) : ∀ x ∈ J, D x ∈ K := by
  induction w971667 using Submodule.span_induction with
  | mem D' hD' => exact h D' hD'
  | zero =>
      intro x _
      simp
  | add D1 D2 _ _ ih1 ih2 =>
      intro x hx
      simpa using Submodule.add_mem K (ih1 x hx) (ih2 x hx)
  | smul a D1 _ ih =>
      intro x hx
      have h2 : (a • D1) x = a * D1 x := by simp
      rw [h2]
      exact Ideal.mul_mem_left K a (ih x hx)

theorem w754393 (k : Type*) [CommRing k] {S : Type*} [CommRing S]
    [Algebra k S] (w447535 : Set (Derivation k S S))
    (hD : Submodule.span S w447535 = ⊤) (J : Ideal S) :
    w516337 k J = J ⊔ Ideal.span {x : S | ∃ D ∈ w447535, ∃ y ∈ J, D y = x} := by
  refine le_antisymm ?_ ?_
  · rw [w965287]
    refine ⟨le_sup_left, fun D x hx => ?_⟩
    refine w148263 w447535 J _ ?_ ?_ x hx
    · intro D' hD' y hy
      exact Submodule.mem_sup_right (Ideal.subset_span ⟨D', hD', y, hy, rfl⟩)
    · rw [hD]
      exact Submodule.mem_top
  · refine sup_le (w359464 k J) ?_
    rw [Ideal.span_le]
    rintro x ⟨D, _, y, hy, rfl⟩
    exact w441353 k J D hy

theorem w411965 (k : Type*) [CommRing k] {S : Type*} [CommRing S]
    [Algebra k S] (w447535 : Set (Derivation k S S))
    (hD : Submodule.span S w447535 = ⊤) (G : Set S) :
    w516337 k (Ideal.span G) =
      Ideal.span G ⊔ Ideal.span {x : S | ∃ D ∈ w447535, ∃ g ∈ G, D g = x} := by
  have key : ∀ D : Derivation k S S, D ∈ Submodule.span S w447535 →
      ∀ y ∈ Ideal.span G,
        D y ∈ (Ideal.span G ⊔ Ideal.span {x : S | ∃ D ∈ w447535, ∃ g ∈ G, D g = x} : Ideal S) := by
    intro D w971667
    induction w971667 using Submodule.span_induction with
    | mem D' hD' =>
        intro y hy
        refine w958088 D' le_sup_left ?_ hy
        intro g hg
        exact Submodule.mem_sup_right (Ideal.subset_span ⟨D', hD', g, hg, rfl⟩)
    | zero =>
        intro y _
        exact Submodule.zero_mem _
    | add D1 D2 _ _ ih1 ih2 =>
        intro y hy
        exact Submodule.add_mem _ (ih1 y hy) (ih2 y hy)
    | smul a D1 _ ih1 =>
        intro y hy
        exact Ideal.mul_mem_left _ a (ih1 y hy)
  refine le_antisymm ?_ ?_
  · rw [w965287]
    refine ⟨le_sup_left, fun D y hy => ?_⟩
    refine key D ?_ y hy
    rw [hD]
    exact Submodule.mem_top
  · refine sup_le (w359464 k _) ?_
    rw [Ideal.span_le]
    rintro x ⟨D, _, g, hg, rfl⟩
    exact w441353 k _ D (Ideal.subset_span hg)

theorem w901210 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (I J : Ideal S) :
    w516337 k (I * J) ≤ I * w516337 k J ⊔ J * w516337 k I := by
  rw [w965287]
  constructor
  · rw [Ideal.mul_le]
    intro r hr s hs
    exact Submodule.mem_sup_left (Ideal.mul_mem_mul hr (w359464 k J hs))
  · intro D x hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro m hm n hn
      simp only [Derivation.leibniz, smul_eq_mul]
      refine Submodule.add_mem _ ?_ ?_
      · exact Submodule.mem_sup_left
          (Ideal.mul_mem_mul hm (w441353 k J D hn))
      · exact Submodule.mem_sup_right
          (Ideal.mul_mem_mul hn (w441353 k I D hm))
    · intro a b ha hb
      rw [map_add]
      exact Submodule.add_mem _ ha hb

private theorem w109526 (k : Type*) [CommRing k] {S : Type*} [CommRing S]
    [Algebra k S] (J : Ideal S) (D : Derivation k S S) :
    ∀ n : ℕ, ∀ x ∈ J ^ (n + 1), D x ∈ J ^ n * w516337 k J := by
  intro n
  induction n with
  | zero =>
      intro x hx
      have hx' : x ∈ J := by simpa using hx
      have h := w441353 k J D hx'
      simpa using h
  | succ n ih =>
      intro x hx
      rw [pow_succ] at hx
      refine Submodule.mul_induction_on hx ?_ ?_
      · intro a ha b hb
        have hL : D (a * b) = a * D b + b * D a := by
          rw [D.leibniz, smul_eq_mul, smul_eq_mul]
        rw [hL]
        refine Submodule.add_mem _ ?_ ?_
        · exact Ideal.mul_mem_mul ha (w441353 k J D hb)
        · have h2 : b * D a ∈ J * (J ^ n * w516337 k J) :=
            Ideal.mul_mem_mul hb (ih a ha)
          have h3 : J * (J ^ n * w516337 k J) = J ^ (n + 1) * w516337 k J := by
            rw [← mul_assoc, pow_succ, mul_comm J (J ^ n)]
          rwa [h3] at h2
      · intro y z hy hz
        simpa using Submodule.add_mem _ hy hz

theorem w690889 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (J : Ideal S) (n : ℕ) : w516337 k (J ^ (n + 1)) ≤ J ^ n * w516337 k J := by
  rw [w965287]
  refine ⟨?_, ?_⟩
  · rw [pow_succ]
    exact Ideal.mul_le.mpr fun a ha b hb => Ideal.mul_mem_mul ha (w359464 k J hb)
  · intro D x hx
    exact w109526 k J D n x hx

private theorem w785467 {k : Type*} [CommRing k] {S : Type*}
    [CommRing S] [Algebra k S] (J : Ideal S) (D : Derivation k S S) :
    ∀ n : ℕ, ∀ x ∈ J ^ (n + 1), D x ∈ J ^ n := by
  intro n
  induction n with
  | zero =>
      intro x _
      rw [pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
  | succ n ih =>
      intro x hx
      rw [pow_succ] at hx
      refine Submodule.mul_induction_on hx ?_ ?_
      · intro a ha b hb
        simp only [Derivation.leibniz, smul_eq_mul]
        refine Submodule.add_mem _ (Ideal.mul_mem_right _ _ ha) ?_
        have hb' : D a * b ∈ J ^ n * J := Ideal.mul_mem_mul (ih a ha) hb
        rw [← pow_succ] at hb'
        rw [mul_comm b (D a)]
        exact hb'
      · intro a b ha hb
        rw [map_add]
        exact Submodule.add_mem _ ha hb

theorem w127283 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (J : Ideal S) (n : ℕ) : w516337 k (J ^ (n + 1)) ≤ J ^ n := by
  rw [w965287]
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro m hm y _
      exact Ideal.mul_mem_right _ _ hm
    · intro a b ha hb
      exact Submodule.add_mem _ ha hb
  · intro D x hx
    exact w785467 J D n x hx

private theorem w551612 {S : Type*} [CommRing S] (J : Ideal S) (m : ℕ) :
    J ^ (m + 1) ≤ J ^ m := by
  rw [pow_succ]
  exact Ideal.mul_le.mpr fun r hr s _ => Ideal.mul_mem_right s _ hr

theorem w072461 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (J : Ideal S) (n : ℕ) : w516337 k (J ^ n) ≤ J ^ (n - 1) := by
  obtain _ | m := n
  · have h : (J ^ (0 - 1 : ℕ) : Ideal S) = ⊤ := by simp
    exact le_top.trans h.ge
  · have key : w516337 k (J ^ (m + 1)) ≤ J ^ m := by
      rw [w965287]
      exact ⟨w551612 J m,
        fun D x hx => w785467 J D m x hx⟩
    exact key

theorem w768549 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    {I P : Ideal S} {n : ℕ} (h : I ≤ P ^ n) : w516337 k I ≤ P ^ (n - 1) := by
  cases n with
  | zero =>
      have hP : P ^ (0 - 1) = (⊤ : Ideal S) := by
        rw [Nat.zero_sub, pow_zero, Ideal.one_eq_top]
      exact le_of_le_of_eq le_top hP.symm
  | succ m =>
      have h2 : w516337 k I ≤ P ^ m :=
        (w458067 k h).trans (w127283 k P m)
      have hm : m + 1 - 1 = m := by omega
      exact le_of_le_of_eq h2 (congrArg (fun i => P ^ i) hm.symm)

theorem w504077 (k : Type*) [CommRing k] {S : Type*} [CommRing S]
    [Algebra k S] (J : Ideal S) (f : KaehlerDifferential k S →ₗ[S] S) {x : S} (hx : x ∈ J) :
    f (KaehlerDifferential.D k S x) ∈ w516337 k J := by
  have h := w441353 k J (f.compDer (KaehlerDifferential.D k S)) hx
  exact h

theorem w556429 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (J : Ideal S) :
    w516337 k J =
      J ⊔ Ideal.span {x : S | ∃ f : KaehlerDifferential k S →ₗ[S] S, ∃ y ∈ J,
        f (KaehlerDifferential.D k S y) = x} := by
  refine le_antisymm ?_ ?_
  · rw [w965287]
    refine ⟨le_sup_left, fun D x hx => ?_⟩
    refine Submodule.mem_sup_right (Ideal.subset_span ?_)
    exact ⟨D.liftKaehlerDifferential, x, hx, D.liftKaehlerDifferential_comp_D x⟩
  · refine sup_le (w359464 k J) ?_
    rw [Ideal.span_le]
    rintro x ⟨f, y, hy, rfl⟩
    exact w441353 k J (f.compDer (KaehlerDifferential.D k S)) hy

theorem w711664 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (J K : Ideal S) :
    w516337 k J ≤ K ↔
      J ≤ K ∧ ∀ f : KaehlerDifferential k S →ₗ[S] S, ∀ x ∈ J,
        f (KaehlerDifferential.D k S x) ∈ K := by
  rw [w965287]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun f x hx => ?_⟩
    have h := h2 (f.compDer (KaehlerDifferential.D k S)) x hx
    simpa using h
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun D x hx => ?_⟩
    have h := h2 D.liftKaehlerDifferential x hx
    rwa [Derivation.liftKaehlerDifferential_comp_D] at h

def w307510 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S] :
    ℕ → Ideal S → Ideal S
  | 0, J => J
  | r + 1, J => w516337 k (w307510 k r J)

theorem w677239 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (J : Ideal S) : w307510 k 0 J = J := rfl

theorem w280806 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (r : ℕ) (J : Ideal S) :
    w307510 k (r + 1) J = w516337 k (w307510 k r J) := rfl

theorem w855767 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (J : Ideal S) : w307510 k 1 J = w516337 k J := rfl

theorem w034189 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (r s : ℕ) (J : Ideal S) :
    w307510 k (r + s) J = w307510 k r (w307510 k s J) := by
  induction r with
  | zero => rw [Nat.zero_add, w677239]
  | succ r ih => rw [Nat.succ_add, w280806, w280806, ih]

theorem w405910 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (r : ℕ) (J : Ideal S) : J ≤ w307510 k r J := by
  induction r with
  | zero => exact (w677239 k J).ge
  | succ r ih =>
      rw [w280806]
      exact ih.trans (w359464 k _)

theorem w627889 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (r : ℕ) : Monotone (w307510 k r : Ideal S → Ideal S) := by
  induction r with
  | zero =>
      intro I J h
      rw [w677239, w677239]
      exact h
  | succ r ih =>
      intro I J h
      rw [w280806, w280806]
      exact w458067 k (ih h)

theorem w901981 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (r : ℕ) (J : Ideal S) : w307510 k r J ≤ w307510 k (r + 1) J := by
  rw [w280806]
  exact w359464 k _

theorem w830227 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    {r r' : ℕ} (h : r ≤ r') (J : Ideal S) :
    w307510 k r J ≤ w307510 k r' J := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm r d, w034189]
  exact w405910 k d _

theorem w588874 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (r n : ℕ) (J : Ideal S) : w307510 k r (J ^ n) ≤ J ^ (n - r) := by
  induction r with
  | zero =>
      refine le_of_eq ?_
      rw [Nat.sub_zero, w677239]
  | succ r ih =>
      rw [w280806]
      have h1 : w516337 k (w307510 k r (J ^ n)) ≤ w516337 k (J ^ (n - r)) :=
        w458067 k ih
      have h2 : w516337 k (J ^ (n - r)) ≤ J ^ (n - r - 1) := w072461 k J (n - r)
      have h3 : n - r - 1 = n - (r + 1) := by omega
      rw [← h3]
      exact h1.trans h2

theorem w234969 (k : Type*) [CommRing k] {S : Type*} [CommRing S]
    [Algebra k S] {I P : Ideal S} {n : ℕ} (r : ℕ) (h : I ≤ P ^ n) :
    w307510 k r I ≤ P ^ (n - r) := by
  induction r with
  | zero =>
      rw [w677239, Nat.sub_zero]
      exact h
  | succ r ih =>
      rw [w280806]
      have h1 : w516337 k (w307510 k r I) ≤ w516337 k (P ^ (n - r)) :=
        w458067 k ih
      have h2 : w516337 k (P ^ (n - r)) ≤ P ^ (n - r - 1) := w072461 k P (n - r)
      have h3 : n - r - 1 = n - (r + 1) := by omega
      rw [h3] at h2
      exact h1.trans h2

private theorem w046045 {S : Type*} [CommRing S] (g : ℕ → Ideal S)
    (n i : ℕ) (hi : i ≤ n) : g i ≤ ⨆ j ≤ n, g j :=
  le_iSup_of_le i (le_iSup_of_le hi le_rfl)

theorem w736064 (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (r : ℕ) (I J : Ideal S) :
    w307510 k r (I * J) ≤
      ⨆ i ≤ r, w307510 k i I * w307510 k (r - i) J := by
  induction r with
  | zero =>
      have h0 : w307510 k 0 (I * J)
          = w307510 k 0 I * w307510 k (0 - 0) J := rfl
      rw [h0]
      exact w046045
        (fun j => w307510 k j I * w307510 k (0 - j) J) 0 0 le_rfl
  | succ r ih =>
      have w424931 : ∀ i : ℕ, i ≤ r →
          w516337 k (w307510 k i I * w307510 k (r - i) J) ≤
            ⨆ j ≤ r + 1, w307510 k j I * w307510 k (r + 1 - j) J := by
        intro i hi
        refine le_trans (w901210 k _ _) (sup_le ?_ ?_)
        · have h1 : r + 1 - i = r - i + 1 := by omega
          have h2 : w307510 k i I * w516337      k (w307510 k (r - i) J)
              = w307510 k i I * w307510          k (r + 1 - i) J := by
            rw [h1, w280806]
          rw [h2]
          exact w046045
            (fun j => w307510 k j I * w307510    k (r + 1 - j) J) (r + 1) i (by omega)
        · have h3 : r + 1 - (i + 1) = r - i := by omega
          have h4 : w307510 k (r - i) J * w516337  k (w307510 k i I)
              = w307510 k (i + 1) I * w307510      k (r + 1 - (i + 1)) J := by
            rw [h3, w280806, mul_comm]
          rw [h4]
          exact w046045
            (fun j => w307510 k j I * w307510      k (r + 1 - j) J) (r + 1) (i + 1)
            (by omega)
      have w137697 : w516337 k (w307510 k r (I * J)) ≤
          ⨆ j ≤ r + 1, w307510 k j I * w307510 k (r + 1 - j) J := by
        refine le_trans (w458067 k ih) ?_
        refine le_trans (w804062 k _) ?_
        refine iSup_le fun i => ?_
        refine le_trans (w804062 k _) ?_
        exact iSup_le fun hi => w424931 i hi
      rw [w280806]
      exact w137697

end w947660
