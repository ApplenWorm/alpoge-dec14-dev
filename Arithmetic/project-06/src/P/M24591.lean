module

public import P.M76425
public import P.M95557

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace w357961.w708050
universe u
variable {R : Type} [CommRing R] {I : Type} (𝒰 : Ultrafilter I) (M : I → w924590.{u} R)
  {ι κ : Type} [Fintype ι] [Fintype κ]

theorem v163967 (f : I → ℝ≥0∞) : Tendsto f 𝒰 (𝓝 (limUnder (𝒰 : Filter I) f)) :=
  tendsto_nhds_limUnder ⟨_, (𝒰.map f).le_nhds_lim⟩

def w097824 (A B : (v747052.v361912 fun i => (M i).tov747052).Sub ι) : ℝ≥0∞ :=
  limUnder (𝒰 : Filter I) fun i => (M i).rel (v747052.w596042 A i) (v747052.w596042 B i)

theorem w101538 (S T : ∀ i, (M i).tov747052.Sub ι) :
    Tendsto (fun i => (M i).rel (S i) (T i)) 𝒰 (𝓝 (w097824 𝒰 M (v747052.w816899 S) (v747052.w816899 T))) := by
  rw [w097824, v747052.w156707, v747052.w156707]
  exact v163967 𝒰 _

theorem w546628 : w433160 (v747052.v361912 fun i => (M i).tov747052) (w097824 𝒰 M) where
  w644840 {ι _ A B} h := by
    obtain ⟨S, rfl⟩ := v747052.w789351.2 A
    obtain ⟨T, rfl⟩ := v747052.w789351.2 B
    refine tendsto_nhds_unique (w101538 𝒰 M S T) ?_
    simp only [fun i => (M i).w644840 (v747052.w201386.1 h i), tendsto_const_nhds]
  w961613 {ι _} A B := by
    obtain ⟨S, rfl⟩ := v747052.w789351.2 A
    obtain ⟨T, rfl⟩ := v747052.w789351.2 B
    rw [← v747052.w591502]
    refine tendsto_nhds_unique (w101538 𝒰 M S (S ⊓ T)) ?_
    simpa only [Pi.inf_apply, w924590.w961613] using w101538 𝒰 M S T
  rel_add {ι _ A B C} h h' := by
    obtain ⟨S, rfl⟩ := v747052.w789351.2 A
    obtain ⟨T, rfl⟩ := v747052.w789351.2 B
    obtain ⟨V, rfl⟩ := v747052.w789351.2 C
    refine tendsto_nhds_unique (w101538 𝒰 M S V) ?_
    simpa only [fun i => (M i).rel_add (v747052.w201386.1 h i) (v747052.w201386.1 h' i)] using
      (w101538 𝒰 M S T).add (w101538 𝒰 M T V)
  rel_map {ι κ _ _} t A B := by
    obtain ⟨S, rfl⟩ := v747052.w789351.2 A
    obtain ⟨T, rfl⟩ := v747052.w789351.2 B
    rw [← v747052.w466645, ← v747052.w543126, ← v747052.w797968]
    refine tendsto_nhds_unique (w101538 𝒰 M _ T) ?_
    simpa only [Pi.sup_apply, w924590.rel_map] using w101538 𝒰 M S fun i => (T i).v663963 t

abbrev pre : w924590.{u} R := w924590.v376620 (v747052.v361912 fun i => (M i).tov747052) (w097824 𝒰 M) (w546628 𝒰 M)

def sym (N : w924590.{u} R) (A B : N.tov747052.Sub ι) : ℝ≥0∞ := N.rel A B + N.rel B A

theorem w582647 (N : w924590.{u} R) (A B C : N.tov747052.Sub ι) : sym N A C ≤ sym N A B + sym N B C := by
  rw [sym, sym, sym, add_add_add_comm, add_comm (N.rel B A)]
  exact add_le_add (N.w668624 A B C) (N.w668624 C B A)

theorem w292762 (S T : ∀ i, (M i).tov747052.Sub ι) :
    Tendsto (fun i => sym (M i) (S i) (T i)) 𝒰 (𝓝 (sym (pre 𝒰 M) (v747052.w816899 S) (v747052.w816899 T))) :=
  (w101538 𝒰 M S T).add (w101538 𝒰 M T S)

theorem w295088 {N : w924590.{u} R} {T : ℕ → N.tov747052.Sub ι} {B : N.tov747052.Sub ι}
    (hB : Tendsto (fun n => sym N (T n) B) atTop (𝓝 0)) {j : ℕ} {δ : ℝ≥0∞}
    (h : ∀ n ≥ j, sym N (T j) (T n) ≤ δ) : sym N (T j) B ≤ δ := by
  refine ge_of_tendsto (x := atTop) (f := fun n => δ + sym N (T n) B) (by simpa using hB.const_add δ) ?_
  exact (eventually_ge_atTop j).mono fun n hn => (w582647 N _ _ _).trans (add_le_add (h n hn) le_rfl)

theorem w578164 {N : w924590.{u} R} (T : ℕ → N.tov747052.Sub ι) {δ : ℕ → ℝ≥0∞} (hδ : Tendsto δ atTop (𝓝 0))
    (m : ℕ∞) (hm : m = ⊤ → N.v875870) (h : ∀ n : ℕ, n < m → ∀ j ≤ n, sym N (T j) (T n) ≤ δ j) :
    ∃ B, ∀ j : ℕ, j < m → sym N (T j) B ≤ δ j := by
  induction m using ENat.recTopCoe with
  | top =>
    have tail : ∀ j, ∀ n ≥ j, sym N (T j) (T n) ≤ δ j := fun j n hn => h n (ENat.natCast_lt_top n) j hn
    obtain ⟨B, hB⟩ := (hm rfl).w645728 T fun ε hε => by
      obtain ⟨k, hk⟩ := (ENNReal.tendsto_atTop_zero.1 hδ) ε hε
      refine ⟨k, fun a ha b hb => ?_⟩
      rcases le_total a b with l | l
      · exact (le_self_add.trans (tail a b l)).trans (hk a ha)
      · exact (le_add_self.trans (tail b a l)).trans (hk b hb)
    exact ⟨B, fun j _ => w295088 hB (tail j)⟩
  | coe m =>
    refine ⟨T (m - 1), fun j hj => ?_⟩
    have hj' : j < m := by exact_mod_cast hj
    exact h (m - 1) (by exact_mod_cast (by omega : m - 1 < m)) j (by omega)

theorem w239695 (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ∀ i, (∀ n, i ∈ s n) → (M i).v875870)
    (S : ℕ → ∀ i, (M i).tov747052.Sub ι) {δ : ℕ → ℝ≥0∞} (hδ : Tendsto δ atTop (𝓝 0))
    (h : ∀ n, ∀ j ≤ n, sym (pre 𝒰 M) (v747052.w816899 (S j)) (v747052.w816899 (S n)) < δ j) :
    ∃ B, ∀ j, sym (pre 𝒰 M) (v747052.w816899 (S j)) B ≤ δ j := by
  obtain ⟨s, hs, hc⟩ := hc
  have w305471 : ∀ n, ∀ᶠ i in (𝒰 : Filter I), ∀ j ≤ n, sym (M i) (S j i) (S n i) ≤ δ j := fun n =>
    (Set.finite_le_nat n).eventually_all.2 fun j hj =>
      ((w292762 𝒰 M (S j) (S n)).eventually_lt_const (h n j hj)).mono fun _ => le_of_lt
  obtain ⟨m, hm, hp⟩ := w849696 𝒰 (fun n i => i ∈ s n ∧ ∀ j ≤ n, sym (M i) (S j i) (S n i) ≤ δ j)
    fun n => Eventually.and (hs n) (w305471 n)
  choose B hB using fun i => w578164 (fun n => S n i) hδ (m i)
    (fun e => hc i fun n => (hp i n (e ▸ ENat.natCast_lt_top n)).1) fun n hn => (hp i n hn).2
  refine ⟨v747052.w816899 B, fun j => le_of_tendsto (w292762 𝒰 M (S j) B) ?_⟩
  exact (hm (j + 1)).mono fun i hi => hB i j (lt_of_lt_of_le (by exact_mod_cast j.lt_succ_self) hi)

theorem w781890 {N : w924590.{u} R} {δ : ℕ → ℝ≥0∞} (hδ : Tendsto δ atTop (𝓝 0)) (pos : ∀ j, 0 < δ j)
    (h : ∀ ι [Fintype ι] (A : ℕ → N.tov747052.Sub ι), (∀ n, ∀ j ≤ n, sym N (A j) (A n) < δ j) →
      ∃ B, ∀ j, sym N (A j) B ≤ δ j) : N.v875870 := by
  refine w924590.w706256 fun ι _ A hA => ?_
  have w257306 : ∀ j, ∃ k, ∀ a ≥ k, ∀ b ≥ k, sym N (A a) (A b) < δ j := fun j => by
    obtain ⟨ε, h₀, h₁⟩ := exists_between (pos j)
    obtain ⟨k, hk⟩ := hA (ε / 2) (ENNReal.half_pos h₀.ne')
    refine ⟨k, fun a ha b hb => lt_of_le_of_lt ?_ h₁⟩
    exact (add_le_add (hk a ha b hb) (hk b hb a ha)).trans_eq (ENNReal.add_halves ε)
  choose k₀ hk₀ using w257306
  have w834517 : ∀ {j n}, j ≤ n → k₀ j ≤ partialSups k₀ n := fun l => le_partialSups_of_le k₀ l
  obtain ⟨B, hB⟩ := h ι (fun n => A (partialSups k₀ n)) fun n j l => hk₀ j _ (w834517 le_rfl) _ (w834517 l)
  refine ⟨B, ENNReal.tendsto_atTop_zero.2 fun ε hε => ?_⟩
  obtain ⟨j, hj⟩ := ENNReal.tendsto_atTop_zero.1 hδ (ε / 2) (ENNReal.half_pos hε.ne')
  refine ⟨k₀ j, fun n hn => (w582647 N _ (A (partialSups k₀ j)) B).trans ?_⟩
  refine le_trans (add_le_add (hk₀ j _ hn _ (w834517 le_rfl)).le (hB j)) ?_
  exact (add_le_add (hj j le_rfl) (hj j le_rfl)).trans_eq (ENNReal.add_halves ε)

theorem w403660 (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ∀ i, (∀ n, i ∈ s n) → (M i).v875870) :
    (pre 𝒰 M).v875870 := by
  refine w781890 ENNReal.tendsto_inv_nat_nhds_zero (fun j => ENNReal.inv_pos.2 (ENNReal.natCast_ne_top j))
    fun ι _ A hA => ?_
  choose S hS using fun n => v747052.w789351.2 (A n)
  obtain rfl : A = fun n => v747052.w816899 (S n) := funext fun n => (hS n).symm
  exact w239695 𝒰 M hc S ENNReal.tendsto_inv_nat_nhds_zero hA

theorem w188710 (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ∀ i, (∀ n, i ∈ s n) → (M i).v875870) :
    ∃ (N : w961244.{u} R) (φ : (v747052.v361912 fun i => (M i).tov747052).Hom N.tov747052), (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
      ∀ ι [Fintype ι] (S T : ∀ i, (M i).tov747052.Sub ι), Tendsto (fun i => (M i).rel (S i) (T i)) 𝒰
        (𝓝 (N.rel (φ.app ι (v747052.w816899 S)) (φ.app ι (v747052.w816899 T)))) := by
  obtain ⟨N, φ, hs, h⟩ := (pre 𝒰 M).w188710 (w403660 𝒰 M hc)
  exact ⟨N, φ, hs, fun ι _ S T => (h ι _ _).symm ▸ w101538 𝒰 M S T⟩

end w357961.w708050
