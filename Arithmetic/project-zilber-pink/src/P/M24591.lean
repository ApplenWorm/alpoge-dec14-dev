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
  simpa only [w097824, v747052.w156707] using v163967 𝒰 fun i => (M i).rel (S i) (T i)

private theorem w257373 {A B : (v747052.v361912 fun i => (M i).tov747052).Sub ι} {a : ℝ≥0∞}
    (h : Tendsto (fun i => (M i).rel (v747052.w596042 A i) (v747052.w596042 B i)) 𝒰 (𝓝 a)) :
    w097824 𝒰 M A B = a :=
  tendsto_nhds_unique (v163967 𝒰 _) h

private theorem w702655 {A B : (v747052.v361912 fun i => (M i).tov747052).Sub ι} (h : A ≤ B) :
    v747052.w596042 A ≤ v747052.w596042 B :=
  v747052.w201386.1 (by rwa [v747052.w444222, v747052.w444222])

theorem w546628 : w433160 (v747052.v361912 fun i => (M i).tov747052) (w097824 𝒰 M) where
  w644840 h := w257373 𝒰 M <| tendsto_const_nhds.congr fun i =>
    ((M i).w644840 (w702655 M h i)).symm
  w961613 A B := by
    rw [← v747052.w444222 A, ← v747052.w444222 B, ← v747052.w591502]
    simp only [w097824, v747052.w156707, Pi.inf_apply, w924590.w961613]
  rel_add hCB hBA := w257373 𝒰 M <| ((v163967 𝒰 _).add (v163967 𝒰 _)).congr
    fun i => ((M i).rel_add (w702655 M hCB i) (w702655 M hBA i)).symm
  rel_map t A B := by
    rw [← v747052.w444222 A, ← v747052.w444222 B, ← v747052.w466645, ← v747052.w797968, ← v747052.w543126]
    simp only [w097824, v747052.w156707, Pi.sup_apply, w924590.rel_map]

abbrev pre : w924590.{u} R :=
  w924590.v376620 (v747052.v361912 fun i => (M i).tov747052) (w097824 𝒰 M) (w546628 𝒰 M)

def sym (N : w924590.{u} R) (A B : N.tov747052.Sub ι) : ℝ≥0∞ := N.rel A B + N.rel B A

theorem w582647 (N : w924590.{u} R) (A B C : N.tov747052.Sub ι) :
    sym N A C ≤ sym N A B + sym N B C := by
  unfold sym
  exact (add_le_add (N.w668624 A B C) (N.w668624 C B A)).trans_eq (by ring)

theorem w292762 (S T : ∀ i, (M i).tov747052.Sub ι) :
    Tendsto (fun i => sym (M i) (S i) (T i)) 𝒰
      (𝓝 (sym (pre 𝒰 M) (v747052.w816899 S) (v747052.w816899 T))) :=
  (w101538 𝒰 M S T).add (w101538 𝒰 M T S)

theorem w295088 {N : w924590.{u} R} {T : ℕ → N.tov747052.Sub ι} {B : N.tov747052.Sub ι}
    (hB : Tendsto (fun n => sym N (T n) B) atTop (𝓝 0)) {j : ℕ} {δ : ℝ≥0∞}
    (h : ∀ n ≥ j, sym N (T j) (T n) ≤ δ) : sym N (T j) B ≤ δ :=
  ge_of_tendsto (by simpa using (tendsto_const_nhds (x := δ)).add hB) <| eventually_atTop.2
    ⟨j, fun n hn => (w582647 N _ (T n) _).trans (add_le_add_left (h n hn) _)⟩

theorem w578164 {N : w924590.{u} R} (T : ℕ → N.tov747052.Sub ι) {δ : ℕ → ℝ≥0∞}
    (hδ : Tendsto δ atTop (𝓝 0))
    (m : ℕ∞) (hm : m = ⊤ → N.v875870) (h : ∀ n : ℕ, n < m → ∀ j ≤ n, sym N (T j) (T n) ≤ δ j) :
    ∃ B, ∀ j : ℕ, j < m → sym N (T j) B ≤ δ j := by
  induction m using ENat.recTopCoe with
  | top =>
    obtain ⟨B, hB⟩ := (hm rfl).w645728 T fun ε hε => by
      obtain ⟨k, hk⟩ := eventually_atTop.1 (hδ.eventually (gt_mem_nhds hε))
      refine ⟨k, fun a ha b hb => ?_⟩
      rcases le_total a b with hab | hab
      · exact le_self_add.trans ((h b (ENat.natCast_lt_top b) a hab).trans (hk a ha).le)
      · exact le_add_self.trans ((h a (ENat.natCast_lt_top a) b hab).trans (hk b hb).le)
    exact ⟨B, fun j _ => w295088 hB fun n hn => h n (ENat.natCast_lt_top n) j hn⟩
  | coe k =>
    refine ⟨T (k - 1), fun j hj => ?_⟩
    rw [Nat.cast_lt] at hj
    exact h _ (Nat.cast_lt.2 (by omega)) j (by omega)

theorem w239695
    (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ∀ i, (∀ n, i ∈ s n) → (M i).v875870)
    (S : ℕ → ∀ i, (M i).tov747052.Sub ι) {δ : ℕ → ℝ≥0∞} (hδ : Tendsto δ atTop (𝓝 0))
    (h : ∀ n, ∀ j ≤ n, sym (pre 𝒰 M) (v747052.w816899 (S j)) (v747052.w816899 (S n)) < δ j) :
    ∃ B, ∀ j, sym (pre 𝒰 M) (v747052.w816899 (S j)) B ≤ δ j := by
  obtain ⟨s, hs, w890153⟩ := hc
  have hp : ∀ n, ∀ᶠ i in (𝒰 : Filter I),
      i ∈ s n ∧ ∀ j ∈ Set.Iic n, sym (M i) (S j i) (S n i) ≤ δ j := fun n =>
    Filter.Eventually.and (hs n) <| (Set.finite_Iic n).eventually_all.2 fun j hj =>
      ((w292762 𝒰 M (S j) (S n)).eventually (gt_mem_nhds (h n j hj))).mono fun _ => le_of_lt
  obtain ⟨m, hm1, w304552⟩ := w849696 𝒰 _ hp
  choose B hB using fun i => w578164 (fun n => S n i) hδ (m i)
    (fun htop => w890153 i fun n => (w304552 i n (htop ▸ ENat.natCast_lt_top n)).1)
    (fun n hn j hj => (w304552 i n hn).2 j hj)
  exact ⟨v747052.w816899 B, fun j => le_of_tendsto (w292762 𝒰 M (S j) B) <|
    (hm1 (j + 1)).mono fun i hi => hB i j ((Nat.cast_lt.2 (Nat.lt_add_one j)).trans_le hi)⟩

theorem w781890 {N : w924590.{u} R} {δ : ℕ → ℝ≥0∞} (hδ : Tendsto δ atTop (𝓝 0))
    (pos : ∀ j, 0 < δ j)
    (h : ∀ ι [Fintype ι] (A : ℕ → N.tov747052.Sub ι), (∀ n, ∀ j ≤ n, sym N (A j) (A n) < δ j) →
      ∃ B, ∀ j, sym N (A j) B ≤ δ j) : N.v875870 := by
  refine w924590.w706256 fun ι _ A hA => ?_
  choose ε hε0 hεδ using fun j => exists_between (pos j)
  choose k hk using fun j => hA _ (ENNReal.half_pos (hε0 j).ne')
  have hsym : ∀ j a b, k j ≤ a → k j ≤ b → sym N (A a) (A b) < δ j := fun j a b ha hb =>
    (add_le_add (hk j a ha b hb) (hk j b hb a ha)).trans_lt
      ((ENNReal.add_halves _).trans_lt (hεδ j))
  obtain ⟨K, hK⟩ : ∃ K : ℕ → ℕ, ∀ j n, j ≤ n → k j ≤ K n :=
    ⟨fun n => (Finset.range (n + 1)).sup k,
      fun j n hjn => Finset.le_sup (f := k) (Finset.mem_range.2 (by omega))⟩
  obtain ⟨B, hB⟩ := h ι (fun n => A (K n)) fun n j hjn => hsym j _ _ (hK j j le_rfl) (hK j n hjn)
  refine ⟨B, ENNReal.tendsto_nhds_zero.2 fun e he => ?_⟩
  obtain ⟨j, hj⟩ := ((hδ.add hδ).eventually (gt_mem_nhds (by rwa [add_zero]))).exists
  exact eventually_atTop.2 ⟨k j, fun n hn => (w582647 N _ (A (K j)) _).trans
    ((add_le_add (hsym j n (K j) hn (hK j j le_rfl)).le (hB j)).trans hj.le)⟩

theorem w403660
    (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ∀ i, (∀ n, i ∈ s n) → (M i).v875870) :
    (pre 𝒰 M).v875870 :=
  w781890 ENNReal.tendsto_inv_nat_nhds_zero (fun j => by simp) fun ι _ A hA => by
    simpa only [v747052.w444222] using w239695 𝒰 M hc (fun n => v747052.w596042 (A n))
      ENNReal.tendsto_inv_nat_nhds_zero (by simpa only [v747052.w444222] using hA)

theorem w188710
    (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ∀ i, (∀ n, i ∈ s n) → (M i).v875870) :
    ∃ (N : w961244.{u} R) (φ : (v747052.v361912 fun i => (M i).tov747052).Hom N.tov747052),
      (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
      ∀ ι [Fintype ι] (S T : ∀ i, (M i).tov747052.Sub ι), Tendsto (fun i => (M i).rel (S i) (T i)) 𝒰
        (𝓝 (N.rel (φ.app ι (v747052.w816899 S)) (φ.app ι (v747052.w816899 T)))) := by
  obtain ⟨N, φ, hs, hr⟩ := w924590.w188710 (pre 𝒰 M) (w403660 𝒰 M hc)
  exact ⟨N, φ, hs, fun ι _ S T => hr ι _ _ ▸ w101538 𝒰 M S T⟩

end w357961.w708050
