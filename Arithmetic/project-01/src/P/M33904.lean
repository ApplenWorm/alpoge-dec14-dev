import P.M21015
import P.M78531

namespace w823596.w946637

open w686899 Filter Polynomial

theorem w664263 : ∃ (g : ℕ → ℤ[X]) (d : ℕ → ℕ), Function.Surjective g ∧ Computable d ∧
    (Computable fun x : ℕ × ℕ => (g x.1).coeff x.2) ∧ ∀ n, (g n).natDegree ≤ d n := by
  obtain ⟨f, hf, hf'⟩ : ∃ f : ℕ → List ℤ, Computable f ∧ ∀ q, f (Encodable.encode q) = q :=
    ⟨fun n => (Encodable.decode n).getD default,
      Computable.option_getD Computable.decode (Computable.const _), by simp⟩
  have hc : ∀ (l : List ℤ) i,
      (∑ i ∈ Finset.range l.length, monomial i (l.getD i 0)).coeff i = l.getD i 0 := by
    intro l i
    simp only [finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with h
    · rfl
    · rw [List.getD_eq_default _ _ (not_lt.1 h)]
  refine ⟨fun n => ∑ i ∈ Finset.range (f n).length, monomial i ((f n).getD i 0),
    fun n => (f n).length, fun P => ⟨Encodable.encode ((List.range (P.natDegree + 1)).map P.coeff), ?_⟩,
    by fun_prop, by simp only [hc]; fun_prop, fun n => natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_⟩
  · ext i
    rw [hc, hf']
    by_cases h : i < P.natDegree + 1
    · simp [h]
    · rw [List.getD_eq_default _ _ (by simpa using h), coeff_eq_zero_of_natDegree_lt (by omega)]
  · rw [hc, List.getD_eq_default _ _ hi.le]

section
variable {Ω : Type} [Field Ω] (g : ℕ → ℤ[X]) (d : ℕ → ℕ)

def w816339 (n : ℕ) : Set Ω := {z | z = 0 ∨ g n ≠ 0 ∧ ((g n).map (Int.castRingHom Ω)).IsRoot z}

def v640539 (n : ℕ) (v : ℕ → Ω) : Prop := ∀ z, (∃ i < d n + 1, z = v (Nat.pair n i)) ↔ z ∈ w816339 g n

def w899098 (k : ℕ) : ℕ := Nat.pair k.unpair.1 (min k.unpair.2 (d k.unpair.1))

def w843625 (q : Fin 4 → ℕ) (v : ℕ → Ω) : Prop :=
  v (w899098 d (q 0)) * v (w899098 d (q 1)) + v (w899098 d (q 2)) = v (w899098 d (q 3))

variable {g d}

theorem v640539.congr {n : ℕ} {v w : ℕ → Ω} (h : v640539 g d n v)
    (e : ∀ i < d n + 1, v (Nat.pair n i) = w (Nat.pair n i)) : v640539 g d n w := fun z =>
  (exists_congr fun i => and_congr_right fun hi => by rw [e i hi]).trans (h z)

theorem v640539.v509008 {k : ℕ} {v : ℕ → Ω} (h : v640539 g d k.unpair.1 v) :
    v (w899098 d k) ∈ w816339 g k.unpair.1 := (h _).1 ⟨_, by omega, rfl⟩

theorem w629729 {n i : ℕ} (h : i < d n + 1) : w899098 d (Nat.pair n i) = Nat.pair n i := by
  rw [w899098, Nat.unpair_pair, min_eq_left (Nat.le_of_lt_succ h)]

variable [CharZero Ω]

theorem w926859 (hd : ∀ n, (g n).natDegree ≤ d n) : ∃ v : ℕ → Ω, ∀ n, v640539 g d n v := by
  refine ⟨fun k => ((g k.unpair.1).map (Int.castRingHom Ω)).roots.toList.getD k.unpair.2 0,
    fun n z => ?_⟩
  have h1 : ((g n).map (Int.castRingHom Ω)).roots.toList.length ≤ d n := by
    rw [Multiset.length_toList]
    exact (card_roots' _).trans (natDegree_map_le.trans (hd n))
  have h2 : z ∈ w816339 g n ↔ z = 0 ∨ z ∈ ((g n).map (Int.castRingHom Ω)).roots.toList := by
    rw [Multiset.mem_toList, mem_roots',
      Polynomial.map_ne_zero_iff (Int.castRingHom Ω).injective_int]
    rfl
  simp only [Nat.unpair_pair, h2]
  generalize ((g n).map (Int.castRingHom Ω)).roots.toList = l at h1
  constructor
  · rintro ⟨i, -, rfl⟩
    by_cases h : i < l.length
    · right; simp [h]
    · exact Or.inl (List.getD_eq_default _ _ (not_lt.1 h))
  · rintro (rfl | h)
    · exact ⟨d n, by omega, (List.getD_eq_default _ _ h1).symm⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
      exact ⟨i, by omega, by simp [hi]⟩

omit [CharZero Ω] in
theorem w201306 (x : ℕ → {v : ℕ → Ω // ∀ n, v640539 g d n v}) :
    ∃ y : {v : ℕ → Ω // ∀ n, v640539 g d n v}, ∀ q, ∃ᶠ n in atTop, (w843625 d q (x n).1 ↔ w843625 d q y.1) := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have : ∀ k, ∃ c, ∀ᶠ m in U, (x m).1 (w899098 d k) = c := by
    intro k
    have hf : (w816339 g k.unpair.1 : Set Ω).Finite :=
      (Set.finite_range fun i : Fin (d k.unpair.1 + 1) => (x 0).1 (Nat.pair k.unpair.1 i)).subset
        fun z hz => by
          obtain ⟨i, hi, rfl⟩ := ((x 0).2 _ z).2 hz
          exact ⟨⟨i, hi⟩, rfl⟩
    obtain ⟨c, -, hc⟩ := (Ultrafilter.eventually_exists_mem_iff (f := U)
      (P := fun c m => (x m).1 (w899098 d k) = c) hf).1
      (Eventually.of_forall fun m => ⟨_, ((x m).2 _).v509008, rfl⟩)
    exact ⟨c, hc⟩
  choose y hy using this
  have hy' : ∀ k, ∀ᶠ m in U, (x m).1 (w899098 d k) = y (w899098 d k) := fun k => by
    have := hy (w899098 d k)
    rwa [show w899098 d (w899098 d k) = w899098 d k from w629729 (by omega)] at this
  refine ⟨⟨y, fun n => ?_⟩, fun q => Frequently.filter_mono (Eventually.frequently ?_)
    (Ultrafilter.of_le atTop)⟩
  · obtain ⟨m, hm⟩ := (eventually_all.2 fun i : Fin (d n + 1) => hy (Nat.pair n i)).exists
    exact ((x m).2 n).congr fun i hi => by rw [← hm ⟨i, hi⟩, w629729 hi]
  · filter_upwards [eventually_all.2 fun j => hy' (q j)] with m hm
    simp only [w843625, hm]

end

theorem w117348 {g : ℕ → ℤ[X]} {d : ℕ → ℕ} (h1 : Computable d)
    (h2 : Computable fun x : ℕ × ℕ => (g x.1).coeff x.2) (hd : ∀ n, (g n).natDegree ≤ d n) :
    v750849 fun n _ _ v => v640539 g d n v := by
  have a0 : ComputablePred fun n => g n ≠ 0 :=
    (w409585 (r := fun n i => (g n).coeff i = 0) (w432057 h2 (const 0))
      (l := fun n => List.range (d n + 1)) (by fun_prop)).not.of_eq fun n => not_congr
      ⟨fun h => Polynomial.ext fun i => by
        by_cases hi : i < d n + 1
        · exact h i (List.mem_range.2 hi)
        · exact coeff_eq_zero_of_natDegree_lt (by have := hd n; omega), fun h => by simp [h]⟩
  have a1 := ((w239940.v910903 (A := ℕ × ℕ) (const 0)).eq (w239940.v910903 (i := fun x => 1 + Nat.pair x.1 x.2)
    (by fun_prop))).w818259 (n := fun n => d n + 1) (by fun_prop)
  have a2 := (w239940.w431746 ((w239940.int h2).mul ((w239940.v910903 (const 0)).pow Computable.snd))
    (n := fun n => d n + 1) (by fun_prop)).eq w239940.v665726
  refine ((a1.iff (((w239940.v910903 (const 0)).eq w239940.v665726).v458903 ((v750849.const a0).v873474 a2))).w917000
    (const 1)).w587039 fun n p _ v => ?_
  have e : ∀ z : PadicAlgCl p, ((g n).map (Int.castRingHom _)).IsRoot z ↔
      ∑ i ∈ Finset.range (d n + 1), ((g n).coeff i : PadicAlgCl p) * z ^ i = 0 := fun z => by
    rw [IsRoot, eval_map, eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (hd n))]
    rfl
  simp only [v640539, w816339, Set.mem_ofPred_eq, e]
  constructor
  · intro h z
    have := h [z] rfl
    simp only [w311449 (w := [z]) (n := 1) rfl] at this
    exact this
  · intro h w hw
    simpa only [w311449 hw] using h (v987712 w v 0)

theorem w936750 (h : w122581) : ∃ _ : Primcodable w340002, w064767 := by
  classical
  obtain ⟨g, d, hg, h1, h2, hd⟩ := w664263
  have hix : Computable (w899098 d) := by unfold w899098; fun_prop
  have w573381 : ∀ j, w239940 fun (x : List ((Fin 4 → ℕ) × Bool) × (Fin 4 → ℕ) × Bool) _ _ v =>
      v (w899098 d (x.2.1 j)) := fun j => w239940.v910903 (by fun_prop)
  have hb : ∀ j, v750849 fun (x : List ((Fin 4 → ℕ) × Bool) × (Fin 4 → ℕ) × Bool) _ _ v =>
      v640539 g d (x.2.1 j).unpair.1 v := fun j => (w117348 h1 h2 hd).index (by fun_prop)
  have h3 := w248529 h (((v750849.w911100 hb).v873474 (((((w573381 0).mul (w573381 1)).add (w573381 2)).eq (w573381 3)).iff
    (v750849.const (w432057 (snd Computable.snd) (const true))))).w785399 id')
  obtain ⟨x, hx⟩ := w718807 (A := ℕ) (G := fun p => Fact p.Prime)
    (X := fun p _ => {v : ℕ → PadicAlgCl p // ∀ n, v640539 g d n v}) (fun p _ q v => w843625 d q v.1)
    (fun p _ => nonempty_subtype.2 (w926859 hd))
    (h3.of_eq fun z => exists_congr fun hp => ⟨fun ⟨v, w573381⟩ => by
      obtain ⟨u, hu⟩ := w926859 (Ω := PadicAlgCl z.1) hd
      refine ⟨⟨fun k => if v640539 g d k.unpair.1 v then v k else u k, fun n => ?_⟩, fun q hq => ?_⟩
      · by_cases hn : v640539 g d n v
        · exact hn.congr fun i _ => by simp [hn]
        · exact (hu n).congr fun i _ => by simp [hn]
      · have w456038 : ∀ j, v640539 g d (w899098 d (q.1 j)).unpair.1 v := fun j => by
          rw [w899098, Nat.unpair_pair]; exact (w573381 q hq).1 j
        simp only [w843625, w456038, if_true]
        exact (w573381 q hq).2,
      fun ⟨v, w573381⟩ => ⟨v.1, fun q hq => ⟨fun j => v.2 _, w573381 q hq⟩⟩⟩)
    fun p _ => w201306
  obtain ⟨v, w573381, h4⟩ : ∃ v : ℕ → PadicAlgCl 2, (∀ n, v640539 g d n v) ∧
      ComputablePred fun q => w843625 d q v :=
    ⟨_, (x 2 inferInstance).2, (w536098 hx (g := fun q => (2, q)) (by fun_prop)).of_eq fun q =>
      ⟨fun ⟨_, h⟩ => h, fun h => ⟨_, h⟩⟩⟩
  have hm : ∀ P : ℤ[X], P.map (Int.castRingHom (PadicAlgCl 2)) =
      (P.map (Int.castRingHom w340002)).map (v602423 2) := fun P => by
    rw [Polynomial.map_map, RingHom.ext_int (RingHom.comp _ _) (Int.castRingHom _)]
  have : ∀ k, ∃ z, v602423 2 z = v (w899098 d k) := by
    intro k
    rcases (w573381 k.unpair.1).v509008 with h5 | ⟨h5, w911673⟩
    · exact ⟨0, by rw [h5, map_zero]⟩
    · rw [hm] at w911673
      exact (IsAlgClosed.splits _).mem_range_of_isRoot
        ((Polynomial.map_ne_zero_iff (Int.castRingHom w340002).injective_int).2 h5) w911673
  choose ν hν using this
  refine w487819 (ν := ν) (fun z => ?_) (h4.of_eq fun q => ?_)
  · obtain ⟨P, w586492, hP⟩ : IsAlgebraic ℤ z :=
      (IsFractionRing.isAlgebraic_iff ℤ ℚ w340002).2 ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic z)
    obtain ⟨n, rfl⟩ := hg P
    rw [aeval_def, RingHom.ext_int (algebraMap ℤ w340002) (Int.castRingHom w340002), ← eval_map] at hP
    obtain ⟨i, hi, h5⟩ := (w573381 n (v602423 2 z)).2 (Or.inr ⟨w586492, by rw [hm]; exact IsRoot.map hP⟩)
    exact ⟨Nat.pair n i, (v602423 2).injective (by rw [hν, w629729 hi, h5])⟩
  · simp only [w843625, ← hν, ← map_mul, ← map_add, (v602423 2).injective.eq_iff]

end w823596.w946637

namespace w823596

theorem w936750 (h : w122581) : ∃ _ : Primcodable w340002, w686899.w064767 :=
  w946637.w936750 h

end w823596
