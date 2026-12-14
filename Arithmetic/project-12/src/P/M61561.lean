import P.M29773
import P.M49265
import P.M81749
import P.M83519
import P.M61979

noncomputable section
namespace w439130.w208215
open Classical w439130.w469703 w439130.w057554

def w956795.w139931 : Prop := ∀ (K F : Type) [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] [CharZero K]
  [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (b : Fin 4 → F) (X L : Γ) (w450000 : K),
  w376741.w897359 D b → v468383 K S.w579066 → Nonempty S.Dir → w376741.Flat S b X → w376741.w783729 S b L →
  S.w579066 (algebraMap K F w450000) = L → ∃ c : K, ‖c‖ = 1 ∧ w800291 D b w450000 c S.w579066 ∧ ∀ d, w800291 D b w450000 c (S.w d)

theorem w288925 {F : Type} [Field F] (N : ℕ) (L : List F) : (w111896 N L).Finite := by
  refine ((Set.Finite.pi' fun _ : Fin L.length => Set.finite_Icc (-(N : ℤ)) N).image
    fun e => ∏ i, L.get i ^ e i).subset ?_
  rintro g ⟨e, he, rfl⟩
  exact ⟨e, fun i => abs_le.1 (he i), rfl⟩

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {B : Set F} {T T' : (F → F) → Set F}
theorem w786363 (a : Fin 4 → F) : (w376741.v929462 D a).Finite := by
  refine (Set.finite_iUnion fun q : Fin 4 × Fin 4 => Set.toFinite
    ({a q.1, a q.1 ^ 8 + a q.2 ^ 8, a q.1 ^ 8 - a q.2 ^ 8, v132842 D a q.1 q.2} : Set F)).subset ?_
  rintro g ⟨i, j, h⟩
  exact Set.mem_iUnion.2 ⟨(i, j), h⟩
def w682651 (C : Complex 2 K F D B T) (h : ∀ δ, T' δ ⊆ T δ) : Complex 2 K F D B T' where
  V := C.V
  finite := C.finite
  root := C.root
  S := C.S
  Edge := C.Edge
  symm := C.symm
  kinds x d := (C.kinds x d).imp id (Or.imp id fun ⟨n, hn, u, a1, a2, a3, w560602, w531508⟩ =>
    ⟨n, hn, u, a1, a2, a3, w560602, fun g hg => w531508 g (h _ hg)⟩)
  edge e e' he := ⟨(C.edge e e' he).1, (C.edge e e' he).2.imp fun _ b => ⟨b.1, fun g hg => b.2 g (h _ hg)⟩⟩
  conn := C.conn
def w071241 {C : Complex 2 K F D B T} (c : Core C) (h : ∀ δ, T' δ ⊆ T δ) : Core (w682651 C h) where
  core := c.core
  up := c.up
  w694462 := c.w694462
  height := c.height
  side := c.side
  full := c.full
  marks u hu hg := by
    obtain ⟨x, d, m⟩ := c.marks u hu hg
    exact ⟨x, d, fun g hg => m.1 g (h _ hg), m.2⟩
theorem w595864 (C : Complex 2 K F D B T) (k : K) (h : ∀ δ, algebraMap K F k ∈ T δ) (x : C.V) :
    (C.S x).w579066 (algebraMap K F k) = (C.S C.root).w579066 (algebraMap K F k) := by
  induction C.conn x with
  | refl => rfl
  | @tail y z _ s ih =>
    obtain ⟨d, d', s⟩ := s
    obtain ⟨len, -, b⟩ := (C.edge _ _ s).2
    have w747348 : w553964 ((C.S z).w d' (algebraMap K F k)) = w553964 ((C.S y).w d (algebraMap K F k)) -
      len * w875373 ((C.S y).w d (algebraMap K F k)) := (b _ (h _)).2.1
    rw [(C.S y).const, Int.cast_zero, mul_zero, sub_zero, (C.S y).size, (C.S z).size] at w747348
    rw [← ih]
    rcases eq_or_ne (algebraMap K F k) 0 with e | e
    · simp [e]
    · have c1 := (C.S z).w579066.ne_zero_iff.2 e
      have w915672 := (C.S y).w579066.ne_zero_iff.2 e
      exact le_antisymm ((w159508 c1 w915672).2 (Or.inr ⟨w747348, by rw [(C.S y).w342915, (C.S z).w342915]⟩))
        ((w159508 w915672 c1).2 (Or.inr ⟨w747348.symm, by rw [(C.S y).w342915, (C.S z).w342915]⟩))
def w117227 (D : Derivation K F F) (b : Fin 4 → F) (k : K) (w : Valuation F Γ) : Prop :=
  (∀ i j, w (v132842 D b i j) ≤ w (algebraMap K F k * b 3 ^ 2)) ∧ ∃ i j, w (algebraMap K F k * b 3 ^ 2) ≤ w (v132842 D b i j)
variable {b : Fin 4 → F} {k : K} {w w' : Valuation F Γ}
theorem w117227.v831783 (h : w117227 D b k w) (e : w'.IsEquiv w) : w117227 D b k w' :=
  ⟨fun i j => (e _ _).2 (h.1 i j), h.2.imp fun _ z => z.imp fun _ z => (e _ _).2 z⟩
theorem w117227.f670928 (h : w117227 D b k w) (h0 : b 3 ≠ 0) (h3 : w (b 3) = n746359 w b) : f670928 D w b = w (algebraMap K F k) := by
  obtain ⟨h1, i, j, h2⟩ := h
  rw [w469703.f670928, ← h3, div_eq_iff (pow_ne_zero 2 (w.ne_zero_iff.2 h0)), ← map_pow, ← map_mul]
  exact le_antisymm (Finset.sup_le fun q _ => h1 q.1 q.2) (h2.trans
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2)) (Finset.mem_univ (i, j))))
theorem w117227.v164908 (h : w117227 D b k w) (s : w376741.w897359 D b) : k ≠ 0 := by
  rintro rfl
  exact s.w727026 0 1 (by decide) (by simpa using h.1 0 1)
theorem w343138 (S : v895175 2 K F D) (h0 : b 3 ≠ 0) : ∃ k, w117227 D b k S.w579066 := by
  obtain ⟨⟨i, j⟩, h⟩ := Finite.exists_max fun q : Fin 4 × Fin 4 => S.w579066 (v132842 D b q.1 q.2)
  obtain ⟨k, hk⟩ := S.scale (v132842 D b i j / b 3 ^ 2)
  rw [map_div₀, div_eq_iff (S.w579066.ne_zero_iff.2 (pow_ne_zero 2 h0)), ← map_mul] at hk
  exact ⟨k, fun i' j' => (h (i', j')).trans hk.le, i, j, hk.ge⟩
theorem w931963 (h0 : b 3 ≠ 0) (h3 : w (b 3) = n746359 w b) (i j : Fin 4) : w (v132842 D b i j / b 3 ^ 2) ≤ f670928 D w b := by
  rw [map_div₀, map_pow, h3, w469703.f670928, div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul' (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2)) (Finset.mem_univ (i, j))) le_rfl
end

variable {K F : Type} [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  {D : Derivation K F F}
theorem w186314 (p1 : w956795.w047994) (p2 : w956795.w260135) (S : v895175 2 K F D) {a : Fin 4 → F} {ζ : F} {X : Γ}
    (w678004 : ζ ^ 8 = -1) (hs : w376741.w897359 D a) (hd : Nonempty S.Dir) (hO : ∀ d, w376741.v426013 D (S.w d) (S.δ d) a ζ X)
    {w : Valuation F Γ} (hw : w ∈ v878938 K (a 1 / a 3)) (he : S.w579066.IsEquiv w) :
    S.w579066 (a 3) = n746359 S.w579066 a ∧ f670928 D S.w579066 a ^ 2 = X := by
  haveI : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  have up : ∀ d i, S.w d (a i) = n746359 (S.w d) a → S.w579066 (a i) = n746359 S.w579066 a := fun d i h => by
    obtain ⟨k, hk⟩ := w279747 S.w579066 a
    exact le_antisymm (w397330 _ _ _) (hk ▸ w997937 S d (h ▸ w397330 _ _ _))
  have w000418 : ∀ m, S.w579066 (a m) ≠ n746359 S.w579066 a → ∀ d i, i ≠ m → S.w d (a i) = n746359 (S.w d) a := fun m h d i hi => by
    have := w548725 w678004 (p1 K F D _ _ a _ X (w500199 S d w652699) w678004 hs (hO d)).1 i m hi
    rcases max_choice (S.w d (a i)) (S.w d (a m)) with b | b
    · exact b.symm.trans this
    · exact (h (up d m (b.symm.trans this))).elim
  have t1 : S.w579066 (a 1) = S.w579066 (a 3) := by
    have := he.eq_one_iff_eq_one.2 (w258852 hw)
    rwa [map_div₀, div_eq_one_iff_eq (S.w579066.ne_zero_iff.2 (hs.ne 3))] at this
  have h3 : S.w579066 (a 3) = n746359 S.w579066 a := by_contra fun h => h (t1.symm.trans (up hd.some 1 (w000418 3 h _ 1 (by decide))))
  have all : ∀ m, S.w579066 (a m) = n746359 S.w579066 a := fun m => by_contra fun h => by
    obtain ⟨c, hc⟩ := S.regular (a 1 / a 3) fun d => by
      rw [map_div₀, w000418 m h d 1 (fun z => h (z ▸ t1.trans h3)), ← w000418 m h d 3 (fun z => h (z ▸ h3)),
        div_self ((S.w d).ne_zero_iff.2 (hs.ne 3))]
    have := hw.2 (Polynomial.X - Polynomial.C c)
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at this
    refine (he.lt_one_iff_lt_one.1 hc).not_ge ?_
    rw [this]
    refine le_trans ?_ (Finset.le_sup (b := 1) (by simp))
    simp
  obtain ⟨e, w681963⟩ := w127519 K F D S ((w786363 (D := D) a).toFinset.erase 0) (Finset.notMem_erase _ _) hd
  have cmp : ∀ g ∈ w376741.v929462 D a, S.w e g = S.w579066 g := fun g hg => by
    rcases eq_or_ne g 0 with rfl | w586492
    · simp
    · exact w247267 S e (w681963 g (Finset.mem_erase.2 ⟨w586492, (Set.Finite.mem_toFinset _).2 hg⟩))
  have c1 : ∀ i, S.w e (a i) = S.w579066 (a i) := fun i => cmp _ ⟨i, i, Or.inl rfl⟩
  have w915672 : n746359 (S.w e) a = n746359 S.w579066 a := by simp only [n746359, c1]
  have w905775 : ∀ i j, S.w e (v132842 D a i j) = S.w579066 (v132842 D a i j) := fun i j => cmp _ ⟨i, j, Or.inr (Or.inr (Or.inr rfl))⟩
  have b := (p2 K F D _ _ a _ X (w500199 S e w652699) w678004 hs (hO e) fun i => by rw [c1, w915672, all]).2.1
  simp only [f670928, w915672, w905775] at b ⊢
  exact ⟨h3, b⟩
omit [IsUltrametricDist K] [IsAlgClosed K] in
theorem w578252 {V : Type} [Finite V] (S : V → v895175 2 K F D) {b : Fin 4 → F} {l : K} (W : w376741.w208598) (hf : v078632 D)
    (hc : w030724 K F) (s : w376741.w897359 D b) (w702372 : l ≠ 0) (hN : ∀ x, v468383 K (S x).w579066)
    (w511153 : ∀ w ∈ v878938 K (b 1 / b 3), ∃ x, (S x).w579066.IsEquiv w)
    (h : ∀ x, (∃ w ∈ v878938 K (b 1 / b 3), (S x).w579066.IsEquiv w) → (S x).w579066 (b 3) = n746359 (S x).w579066 b ∧
      (∀ i j, (S x).w579066 (v132842 D b i j / b 3 ^ 2) ≤ (S x).w579066 (algebraMap K F l)) ∧
      (S x).w579066 (v132842 D b 2 0 / (b 3 ^ 2 * algebraMap K F l) - b 0 / b 3 * (b 2 / b 3)) < 1) :
    v232698 D (fun j => b j / b 3) l := by
  have le : ∀ g, (∀ x, (∃ w ∈ v878938 K (b 1 / b 3), (S x).w579066.IsEquiv w) → (S x).w579066 g ≤ 1) → Le K (b 1 / b 3) g 1 :=
    fun g z => by simpa using w190236 S (c := 1) hN w511153 fun x hx => by simpa using z x hx
  refine ⟨hf, hc, w397109 s, w231913 hf W (w397109 s), div_self (s.ne 3), w702372,
    fun i j => ⟨le _ fun x hx => ?_, le _ fun x hx => ?_⟩, w303221 S hN w511153 fun x hx => ?_⟩
  · rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((S x).w579066.ne_zero_iff.2 (s.ne 3))), (h x hx).1]
    exact w397330 _ _ _
  · rw [w837989, w075925 b (s.ne 3), map_div₀,
      div_le_one₀ (zero_lt_iff.2 ((S x).w579066.ne_zero_iff.2 ((map_ne_zero _).2 w702372)))]
    exact (h x hx).2.1 j i
  · rw [w837989, w075925 b (s.ne 3), div_div]
    exact (h x hx).2.2

theorem w073823 (p1 : w956795.w047994) (p2 : w956795.w260135) (sf : w956795.w139931) (w001209 : w956795.w725458) (w032096 : w956795.v743419)
    (w160708 : w956795.w426302) (w430807 : w956795.w251522) : w627190 := by
  intro hR w436837 w833363 W hP w099918 K F _ _ _ _ _ _ D a ζ h2 hζ hf hc hW hs
  haveI : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  have w678004 : algebraMap K F ζ ^ 8 = -1 := by rw [← map_pow, hζ, map_neg, map_one]
  obtain ⟨b, hb⟩ : ∃ b : Fin 3 → Fin 4 → F, b = fun i => w376741.w002935 (algebraMap K F ζ) i a := ⟨_, rfl⟩
  have w582664 : ∀ i, w376741.w897359 D (b i) := fun i => hb ▸ w332847 w678004 (D.map_algebraMap ζ) hs i
  have w277002 : b 0 = a := by rw [hb]; rfl
  have ms := w231913 hf W hs
  have hk : ∀ i, ∃ k, ∃ w ∈ v878938 K (b i 1 / b i 3), w117227 D (b i) k w := fun i => by
    obtain ⟨C, ⟨c⟩, h1, -⟩ := hW {1, b i 1 / b i 3} (fun _ => {b i 1 / b i 3}) (Set.toFinite _) fun _ => Set.toFinite _
    obtain ⟨x, hx⟩ := w700302.w693345 C c (fun x => (h1 x).2) (Or.inl rfl) (Or.inr rfl) (fun _ => rfl) fun z => by
      rw [D.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul] at z
      exact (w582664 i).w727026 3 1 (by decide)
        ((mul_eq_zero.1 z).resolve_left (pow_ne_zero 2 (inv_ne_zero ((w582664 i).ne 3))))
    obtain ⟨k, hk⟩ := w343138 (C.S x) ((w582664 i).ne 3)
    exact ⟨k, _, hx, hk⟩
  choose k w hw hz using hk
  obtain ⟨E, w864189, hE⟩ : ∃ E : Set F, E.Finite ∧ ∀ i j l, w569121 D (b i) (k i) j l ∈ E ∧ b i j / b i l ∈ E ∧
      la D a j l / algebraMap K F (k 0) ∈ E ∧ algebraMap K F (k i) ∈ E :=
    ⟨_, Set.finite_iUnion fun q : Fin 3 × Fin 4 × Fin 4 => Set.toFinite ({w569121 D (b q.1) (k q.1) q.2.1 q.2.2,
      b q.1 q.2.1 / b q.1 q.2.2, la D a q.2.1 q.2.2 / algebraMap K F (k 0), algebraMap K F (k q.1)} : Set F),
      fun i j l => ⟨Set.mem_iUnion.2 ⟨(i, j, l), Or.inl rfl⟩, Set.mem_iUnion.2 ⟨(i, j, l), Or.inr (Or.inl rfl)⟩,
        Set.mem_iUnion.2 ⟨(i, j, l), Or.inr (Or.inr (Or.inl rfl))⟩,
        Set.mem_iUnion.2 ⟨(i, j, l), Or.inr (Or.inr (Or.inr rfl))⟩⟩⟩
  obtain ⟨C, ⟨c⟩, h1, h3, h4⟩ := hW (w376741.v929462 D a ∪ Set.range fun q : Fin 3 × Fin 4 => b q.1 q.2)
    (fun δ => w376741.w982453 D δ a (algebraMap K F ζ) ∪ E) ((w786363 a).union (Set.finite_range _))
    fun _ => (w288925 _ _).union w864189
  haveI := C.finite
  have hN := fun x => (h1 x).2
  have w511153 := fun i => h3 (b i 1) (Or.inr ⟨(i, 1), rfl⟩) (b i 3) (Or.inr ⟨(i, 3), rfl⟩)
  have hd : ∀ x, Nonempty (C.S x).Dir := fun x => ⟨c.up x⟩
  have ce := fun i => w595864 C (k i) fun _ => Or.inr (hE i 0 0).2.2.2
  have w144023 : ∀ x {y : K}, ‖y‖ < 1 → (C.S x).w579066 (algebraMap K F y) < 1 := fun x y h =>
    lt_of_not_ge fun z => h.not_ge (by simpa using (hN x 1 y).1 (by simpa using z))
  have w881442 : ∀ {x y z : K}, ‖x - y‖ < 1 → ‖y - z‖ < 1 → ‖x - z‖ < 1 := fun h h' => by
    have := (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h h')
    rwa [sub_add_sub_cancel] at this
  have sub : ∀ δ, w376741.w982453 D δ a (algebraMap K F ζ) ⊆ w376741.w982453 D δ a (algebraMap K F ζ) ∪ E :=
    fun _ => Set.subset_union_left
  obtain ⟨X, -, hO | ⟨i, L, hF⟩⟩ := hP K F D a ζ _ (w682651 C sub) hζ hs ms Set.subset_union_left (w071241 c sub)
  · replace hO : ∀ x d, w376741.v426013 D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F ζ) X := hO
    have w321856 := w511153 0
    have hw0 := hw 0
    have w333658 := hz 0
    have w076856 := fun j l => (hE 0 j l).2.1
    rw [w277002] at w321856 hw0 w333658 w076856
    obtain ⟨y, hy⟩ := w321856 _ hw0
    have hX : ∀ x, (C.S x).w579066 (algebraMap K F (k 0)) ^ 2 = X := fun x => by
      obtain ⟨g1, g2⟩ := w186314 p1 p2 (C.S y) w678004 hs (hd y) (hO y) hw0 hy
      rw [ce, ← ce 0 y, ← (w333658.v831783 hy).f670928 (hs.ne 3) g1, g2]
    have mv : ∀ {w456816 w554041 : Fin 4 → K} {v : Valuation F Γ}, (∀ y : K, ‖y‖ < 1 → v (algebraMap K F y) < 1) →
        w003916 D a (k 0) w456816 v → (∀ i, ‖w456816 i - w554041 i‖ < 1) → w003916 D a (k 0) w554041 v := fun w573381 h r i j hi hj => by
      convert Valuation.map_sub_lt _ (Valuation.map_add_lt _ (h i j hi hj) (w573381 _ (r j))) (w573381 _ (r i)) using 2
      simp only [map_sub]; ring
    obtain ⟨⟨w456816, w823203, t0, w344057⟩, w125360⟩ := w032096 K F D _ _ C {w456816 : Fin 4 → K // w456816 3 = 0 ∧ w456816 0 = w456816 1 + w456816 2 ∧ ∀ i, ‖w456816 i‖ ≤ 1}
      (fun x θ => w003916 D a (k 0) θ.1 (C.S x).w579066 ∧ ∀ d, w003916 D a (k 0) θ.1 ((C.S x).w d))
      (fun e θ => w003916 D a (k 0) θ.1 ((C.S e.1).w e.2)) (fun θ θ' => ∀ i, ‖θ.1 i - θ'.1 i‖ < 1)
      ⟨fun _ _ => by simp, fun h i => by rw [norm_sub_rev]; exact h i, fun h h' i => w881442 (h i) (h' i)⟩
      (fun x _ _ h r => ⟨mv (fun _ => w144023 x) h.1 r, fun d => mv (fun _ z => w500199 _ d (w144023 x z)) (h.2 d) r⟩)
      (fun x => by
        obtain ⟨w456816, a1, a2, a3, w560602, w531508⟩ := w142777 p1 p2 K F D (C.S x) a ζ X (k 0) h2 hζ hs ms (hN x) (hd x) (hO x) (hX x)
        exact ⟨⟨w456816, a1, a2, a3⟩, ⟨w560602, w531508⟩, w531508⟩)
      fun e e' θ θ' he s s' => w430807 K F D _ _ C a (k 0) θ.1 θ'.1 e e' hs.ne h4 hN (fun _ i j => Or.inr (hE 0 i j).2.2.1)
        (fun _ i j => Or.inr (w076856 i j)) θ.2.2.2 θ'.2.2.2 θ.2.1 θ'.2.1 θ.2.2.1 θ'.2.2.1 (fun q hq => w548725 w678004
          (p1 K F D _ _ a _ X (w500199 _ e'.2 w652699) w678004 hs (hO e'.1 e'.2)).1 q.1 q.2 hq) he s s'
    have go := fun x => w183469 p1 p2 w127519 K F D (C.S x) a ζ X (k 0) w456816 h2 hζ hs ms (hN x) (hd x) (hO x) (hX x)
      w823203 t0 w344057 (w125360 x).1 (w125360 x).2
    obtain ⟨v, w573381⟩ := IsAlgClosed.exists_pow_nat_eq (w456816 2 / w456816 1) (by norm_num : 0 < 8)
    obtain ⟨g1, -, -, -, g2⟩ := go y ⟨_, hw0, hy⟩
    obtain ⟨v1, v2, -⟩ := g2 v w573381
    refine ⟨0, k 0 * w456816 1, w578252 C.S W hf hc hs (mul_ne_zero (w333658.v164908 hs) fun z => by simp [z] at g1) hN w321856
      fun x hx => ⟨(go x hx).2.1 3, (go x hx).2.2.1, (go x hx).2.2.2.1⟩, Or.inl ⟨v, v1, v2, ?_, ?_⟩⟩ <;> rw [v1]
    · exact w303221 C.S hN w321856 fun x hx => ((go x hx).2.2.2.2 v w573381).2.2.1
    · exact w303221 C.S hN w321856 fun x hx => ((go x hx).2.2.2.2 v w573381).2.2.2
  · have w278090 := w001209 K F D a ζ _ (w682651 C sub) X L i h2 hζ hf hc hs ms Set.subset_union_left (w071241 c sub) hN hR w436837 w833363
      hF (w099918 K F D a ζ _ (w682651 C sub) hζ hs ms Set.subset_union_left (w071241 c sub) X i L hF)
    have e : w376741.w002935 (algebraMap K F ζ) i a = b i := by rw [hb]
    rw [e] at hF w278090
    replace hF : ∀ x, w376741.Flat (C.S x) (b i) X ∧ w376741.w783729 (C.S x) (b i) L := hF
    have s := w582664 i
    have w358612 := fun x => (C.S x).w579066.ne_zero_iff.2 (s.ne 3)
    have w341874 : ∀ x, (∃ w ∈ v878938 K (b i 1 / b i 3), (C.S x).w579066.IsEquiv w) →
        (∀ j, (C.S x).w579066 (b i j) = n746359 (C.S x).w579066 (b i)) ∧ f670928 D (C.S x).w579066 (b i) = L ∧
        (C.S x).w579066 (b i 2 / b i 3 - 1) < 1 ∧ (C.S x).w579066 (b i 0 / b i 3 - b i 1 / b i 3) < 1 := by
      rintro x ⟨w, hw, he⟩
      have t1 := he.eq_one_iff_eq_one.2 (w258852 hw)
      rw [map_div₀, div_eq_one_iff_eq (w358612 x)] at t1
      obtain ⟨σ, hσ, -⟩ := (hF x).1.2.2.1.1
      obtain ⟨g1, g2⟩ := w143228 _ D _ s.ne s.eq t1 σ hσ
      have w731638 := (hF x).2.1
      rw [w376741.v688224, v081207, g1 0, g1 1, g1 2, g1 3, max_self, min_self, div_self (g1 3 ▸ w358612 x), div_one] at w731638
      exact ⟨g1, w731638, w846252 _ w652699 s.ne s.eq g1 g2⟩
    obtain ⟨y, hy⟩ := w511153 i _ (hw i)
    have hL : ∀ x, (C.S x).w579066 (algebraMap K F (k i)) = L := fun x => by
      obtain ⟨g1, g2, -⟩ := w341874 y ⟨_, hw i, hy⟩
      rw [ce, ← ce i y, ← ((hz i).v831783 hy).f670928 (s.ne 3) (g1 3), g2]
    obtain ⟨⟨m, m1⟩, hm⟩ := w032096 K F D _ _ C {m : K // ‖m‖ = 1} (fun x θ => w800291 D (b i) (k i) θ.1 (C.S x).w579066)
      (fun e θ => w800291 D (b i) (k i) θ.1 ((C.S e.1).w e.2)) (fun θ θ' => ‖θ.1 - θ'.1‖ < 1)
      ⟨fun _ => by simp, fun h => by rwa [norm_sub_rev], w881442⟩
      (fun x _ _ h r j l a1 a2 a3 w560602 => by
        convert Valuation.map_add_lt _ (h j l a1 a2 a3 w560602) (w144023 x r) using 2
        rw [map_sub]; ring)
      (fun x => by
        obtain ⟨m, a1, a2, a3⟩ := sf K F D (C.S x) (b i) X L (k i) s (hN x) (hd x) (hF x).1 (hF x).2 (hL x)
        exact ⟨⟨m, a1⟩, a2, a3⟩)
      fun e e' θ θ' he s1 s2 => w160708 K F D _ _ C (b i) (k i) θ.1 θ'.1 e e' s.ne h4 hN (fun _ j l => Or.inr (hE i j l).1)
        (fun _ j l => Or.inr (hE i j l).2.1) θ.2.le θ'.2.le he s1 s2
    have m0 : m ≠ 0 := fun z => by simp [z] at m1
    have w450000 := (hz i).v164908 s
    refine ⟨i, k i * m, ?_⟩
    rw [e]
    refine ⟨w578252 C.S W hf hc s (mul_ne_zero w450000 m0) hN (w511153 i) fun x hx => ?_,
      Or.inr ⟨⟨w303221 C.S hN (w511153 i) fun x hx => (w341874 x hx).2.2.1,
        w303221 C.S hN (w511153 i) fun x hx => (w341874 x hx).2.2.2⟩, w278090⟩⟩
    obtain ⟨g1, g2, -⟩ := w341874 x hx
    have w247127 : (C.S x).w579066 (algebraMap K F m) = 1 := le_antisymm (by simpa using (hN x m 1).2 (by simp [m1]))
      (by simpa using (hN x 1 m).2 (by simp [m1]))
    have one : ∀ j, (C.S x).w579066 (b i j / b i 3) = 1 := fun j => by rw [map_div₀, g1 j, ← g1 3, div_self (w358612 x)]
    refine ⟨g1 3, fun j l => ?_, ?_⟩
    · rw [map_mul, map_mul, w247127, mul_one, hL, ← g2]; exact w931963 (s.ne 3) (g1 3) j l
    · have w731638 := hm x 0 2 (Or.inl rfl) (Or.inl rfl) (by rw [g1 0, g1 1, max_self]) (by rw [g1 2, g1 3, max_self])
      have := s.ne 0; have := s.ne 2; have := s.ne 3
      have := (map_ne_zero (algebraMap K F)).2 w450000; have := (map_ne_zero (algebraMap K F)).2 m0
      rw [show v132842 D (b i) 2 0 / (b i 3 ^ 2 * algebraMap K F (k i * m)) - b i 0 / b i 3 * (b i 2 / b i 3) =
        (w569121 D (b i) (k i) 0 2 - algebraMap K F m) * (b i 0 / b i 3) * (b i 2 / b i 3) / algebraMap K F m by
          rw [w569121, map_mul]; field_simp, map_div₀, map_mul, map_mul, one, one, w247127, mul_one, mul_one, div_one]
      exact w731638

end w439130.w208215
