module
public import P.M78842
@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.v687446
open w903466 w904492
variable {K : Type} [Field K] {M : w322504.{0} K} {I : Type} [Fintype I]
theorem w158212 {J : Type} [Fintype J] {A : J → M.Sub Unit} {s : J → M.W} :
    s ∈ (w264436 A).1 ↔ ∀ j, s j ∈ v602622 (A j) :=
  w380618 A s
theorem w435285 {n : ℕ} (j : Fin n) {S : M.Sub (Fin n)} {y : M.W} :
    y ∈ v602622 (S.map (v724479 K n j)) ↔ ∃ s ∈ S.1, s j = y := by
  refine exists_congr fun s => and_congr_right fun _ => ?_
  refine ⟨fun h => (by simpa [w830422, v724479, Fin.val_inj] using congrFun h ()), fun h => ?_⟩
  funext u
  simpa [w830422, v724479, Fin.val_inj] using h
theorem w354074 (X : w657597 M) {u : M.tov747052.w775052} (hu : u * u = u) (hX : ∀ e, (X.b e).v240138 u.1)
    (γ : Matrix (Fin 2) (Fin 2) K) (q : ℕ) : (X.w324956 γ q).v240138 u.1 := by
  have := hu
  have h : X.w324956 γ q ≤ v747052.Sub.w884235 u (X.w324956 γ q) := by
    refine iSup_le fun e => (v747052.Sub.w702029 u).le_iff_le.1 ?_
    rw [v747052.Sub.w312588]
    refine le_trans (v747052.Sub.v186788.2 fun y hy => ?_)
      (le_iSup (fun e => ((X.b e).v663963 (w741098 γ e)).map (trunc K q e)) e)
    obtain ⟨z, hz, rfl⟩ := v747052.Sub.v501117.1 hy
    obtain ⟨w, hw, rfl⟩ := v747052.Sub.w046610.1 hz
    refine v747052.Sub.v501117.2 ⟨fun i => u.1 (w i), ?_, rfl⟩
    show v089970 M.W _ (fun i => u.1 (w i)) ∈ (X.b e).1
    rw [v747052.w552759]
    exact hX e _ hw
  exact fun x hx => h hx
theorem w754677 (X : w657597 M) {γ : Matrix (Fin 2) (Fin 2) K} (hγ : γ.det ≠ 0) {r ρ n m : ℕ} (hρ : ρ
    < r)
    (hm : r * m + ρ < n + r) {s : Fin n → M.W} (hs : s ∈ (w889322.pull r (X.w324956 γ) n).1) (w899098 : Fin m →
        Fin n)
    (hix : ∀ b, (w899098 b : ℕ) = r * b + ρ) : (fun b => s (w899098 b)) ∈ (X.w324956 γ m).1 := by
  have hm' : m ≤ (n + r - 1 - ρ) / r := (Nat.le_div_iff_mul_le (by omega)).2
    (by rw [mul_comm]; omega)
  have hs' := (iInf_le (fun ρ' : Fin r => (X.w324956 γ _).v663963 (v918387 K r ρ' n)) ⟨ρ, hρ⟩) hs
  rw [← X.w147143 hγ hm']
  refine ⟨_, hs', funext fun b => ?_⟩
  have hb : (b : ℕ) < (n + r - 1 - ρ) / r := lt_of_lt_of_le b.2 hm'
  rw [w830422, Finset.sum_eq_single ⟨b, hb⟩ (fun j _ hj => by
      rw [show trunc K m _ b j = 0 from ite_eq_right fun h => hj (Fin.ext h.symm), zero_smul]) (by
          simp),
    show trunc K m _ b ⟨b, hb⟩ = 1 from ite_eq_left rfl, one_smul, w830422,
    Finset.sum_eq_single (w899098 b) (fun i _ hi => by
      rw [show v918387 K r ρ n ⟨b, hb⟩ i = 0 from ite_eq_right fun h => hi (Fin.ext (h.trans (hix
          b).symm)), zero_smul])
      (by simp),
    show v918387 K r ρ n ⟨b, hb⟩ (w899098 b) = 1 from ite_eq_left (hix b), one_smul]
theorem w087713 {r a u x w : ℤ} (hu : 0 ≤ u) (hu' : u ≤ r) (hw : 0 ≤ w) (hw' : w < r) :
    r * a + u ≤ r * x + w ↔ a < x ∨ a = x ∧ u ≤ w := by
  constructor
  · intro h
    rcases lt_trichotomy a x with hax | rfl | hax
    · exact Or.inl hax
    · exact Or.inr ⟨rfl, by linarith⟩
    · nlinarith [mul_le_mul_of_nonneg_left (show x + 1 ≤ a by omega) (show 0 ≤ r by omega)]
  · rintro (hax | ⟨rfl, h⟩)
    · nlinarith [mul_le_mul_of_nonneg_left (show a + 1 ≤ x by omega) (show 0 ≤ r by omega)]
    · linarith
namespace w478601
variable {F : w478601 M I} {x : I → ℤ}
theorem v208099.w549712 {c : w904492.v174840 M} {f : I → ℤ} (hc : F.v208099 c f) (X : w657597 M) (γ : Matrix (Fin 2)
    (Fin 2) K)
    (j : Fin (2 * c.R + 1)) {y : M.W} : y ∈ v602622 (X.v382616 γ c.z c.R j ⊓ c.z'.step (j - c.R)) ↔
      ∃ s ∈ (X.w324956 γ (2 * c.R + 1)).1, (∀ i : Fin (2 * c.R + 1),
        s i ∈ v602622 (F.E {k | (c.R : ℤ) - (i : ℕ) + (if (i : ℕ) < j then 1 else 0) ≤ f k})) ∧
        F.p {k | f k = c.R - (j : ℕ)} (s j) = y := by
  have hA : ∀ i : Fin (2 * c.R + 1), c.z.step ((c.R : ℝ) - (i : ℕ) + if (i : ℕ) < (j : ℕ) then 1
      else 0) =
      F.E {k | (c.R : ℤ) - (i : ℕ) + (if (i : ℕ) < j then 1 else 0) ≤ f k} := fun i => by
    rw [← hc.v791119]; congr 1; split_ifs <;> push_cast <;> ring
  have hB : c.z.step ((c.R : ℝ) - (j : ℕ) + 1) = F.E {k | (c.R : ℤ) - (j : ℕ) + 1 ≤ f k} := by
    rw [← hc.v791119]; congr 1; push_cast; ring
  have hC : c.z'.step ((j : ℕ) - (c.R : ℝ)) = F.E {k | f k ≤ (c.R : ℤ) - (j : ℕ)} := by
    rw [← hc.w979995]; congr 1; push_cast; ring
  simp only [w657597.v382616, hA, hB, hC, w362631, w039789]
  constructor
  · rintro ⟨⟨u, hu, v, w573381, rfl⟩, hy⟩
    obtain ⟨s, ⟨w340300, w599326⟩, rfl⟩ := (w435285 j).1 hu
    have hs := w158212.1 w599326
    have hsj := hs j
    simp only [lt_self_iff_false, ite_false, add_zero] at hsj
    have h1 : s j + v ∈ v602622 (F.E ({k | (c.R : ℤ) - (j : ℕ) ≤ f k} ∩ {k | f k ≤ (c.R : ℤ) - (j : ℕ)}))
        := by
      rw [F.w741550]
      exact ⟨Submodule.add_mem _ hsj (w319274 (F.w689939 (by intro k hk; tiles)) w573381), hy⟩
    refine ⟨s, w340300, hs, ?_⟩
    rw [← F.w965311 h1 (B := {k | f k = c.R - (j : ℕ)}) (by tiles), map_add, F.w400189 w573381 (by
        tiles),
      add_zero]
  · rintro ⟨s, w340300, hs, rfl⟩
    have hsj := hs j
    simp only [lt_self_iff_false, ite_false, add_zero] at hsj
    refine ⟨⟨s j, (w435285 j).2 ⟨s, ⟨w340300, w158212.2 hs⟩, rfl⟩, _, ?_, add_sub_cancel _
        _⟩,
      w319274 (F.w689939 (by intro k hk; tiles)) (F.w786214 _ _)⟩
    refine F.w158438 (Submodule.sub_mem _ (w319274 (F.w689939 (by intro k hk; tiles))
        (F.w786214 _ _)) hsj)
      (B := {k | f k = c.R - (j : ℕ)}) ?_ (by tiles)
    simp only [map_sub, F.w529629, Set.inter_self, sub_self]
variable (F x) in
def w332864 (R : ℕ) (J : M.Sub (Fin (2 * R + 1))) : M.Sub Unit :=
  (((J ⊓ w264436 fun i : Fin (2 * R + 1) => F.E {k | (R : ℤ) - (i : ℕ) ≤ x k}) ⊔
    w264436 fun i : Fin (2 * R + 1) => F.E {k | (R : ℤ) - (i : ℕ) < x k}) ⊓
    w264436 fun i : Fin (2 * R + 1) => F.E {k | x k ≤ (R : ℤ) - (i : ℕ)}).map fun _ _ => 1
theorem w433111 {R : ℕ} {J : M.Sub (Fin (2 * R + 1))} {y : M.W} : y ∈ v602622 (F.w332864 x R J) ↔
    ∃ s ∈ J.1, (∀ i : Fin (2 * R + 1), s i ∈ v602622 (F.E {k | (R : ℤ) - (i : ℕ) ≤ x k})) ∧
      ∑ i : Fin (2 * R + 1), F.p {k | x k = R - (i : ℕ)} (s i) = y := by
  have w433224 : ∀ (t : Fin (2 * R + 1) → M.W) u,
      v089970 M.W (fun _ _ => (1 : K) : Matrix Unit (Fin (2 * R + 1)) K) t u = ∑ i, t i :=
    fun t u => (w830422 _ t u).trans (by simp)
  constructor
  · intro hw
    obtain ⟨t, ⟨ht, w000344⟩, e⟩ := v747052.Sub.v501117.1 hw
    obtain ⟨a, ⟨haJ, w200276⟩, b, hb, rfl⟩ := v747052.Sub.v041526.1 ht
    have ha := w158212.1 w200276
    have hb' := w158212.1 hb
    have h3 := w158212.1 w000344
    refine ⟨a, haJ, ha, (Finset.sum_congr rfl fun i _ => ?_).trans ((w433224 _ ()).symm.trans (congrFun
        e ()))⟩
    have w521748 : F.p {k | x k = R - (i : ℕ)} (b i) = 0 := F.w400189 (hb' i) (by tiles)
    have h1 : (a + b) i ∈ v602622 (F.E ({k | (R : ℤ) - (i : ℕ) ≤ x k} ∩ {k | x k ≤ (R : ℤ) - (i : ℕ)}))
        := by
      rw [F.w741550]
      exact ⟨Submodule.add_mem _ (ha i) (w319274 (F.w689939 (by intro k hk; tiles)) (hb' i)), h3 i⟩
    rw [← F.w965311 h1 (B := {k | x k = R - (i : ℕ)}) (by tiles), Pi.add_apply, map_add, w521748,
        add_zero]
  · rintro ⟨s, w340300, hs, rfl⟩
    have hq : ∀ i : Fin (2 * R + 1), F.p {k | x k = R - (i : ℕ)} (s i) ∈ v602622 (F.E {k | (R : ℤ) - (i :
        ℕ) ≤ x k}) :=
      fun i => w319274 (F.w689939 (by intro k hk; tiles)) (F.w786214 _ _)
    refine v747052.Sub.v501117.2 ⟨fun i => F.p {k | x k = R - (i : ℕ)} (s i), ⟨v747052.Sub.v041526.2 ⟨s, ⟨w340300,
      w158212.2 hs⟩, _, w158212.2 fun i => ?_, add_sub_cancel s _⟩, w158212.2 fun i =>
        w319274 (F.w689939 (by intro k hk; tiles)) (F.w786214 _ _)⟩, funext fun u => w433224 _ u⟩
    refine F.w158438 (Submodule.sub_mem _ (hq i) (hs i)) (B := {k | x k = R - (i : ℕ)})
        ?_ (by tiles)
    simp only [map_sub, F.w529629, Set.inter_self, sub_self]
theorem w652548 {R : ℕ} {J : M.Sub (Fin (2 * R + 1))} {h : I → ℤ} (w513829 : ∀ m, J.v240138 (F.p {k | h
    k = m})) :
    F.w441683 h (F.w332864 x R J) := by
  intro m w hw
  obtain ⟨s, w340300, hs, rfl⟩ := w433111.1 hw
  refine w433111.2 ⟨fun i => F.p {k | h k = m} (s i), w513829 m s w340300, fun i => F.w202270 (hs i) (by
      tiles), ?_⟩
  simp only [map_sum, F.w529629, Set.inter_comm]
theorem w255336 {R : ℕ} (hx : ∀ k, |x k| ≤ R) (X : w657597 M) {γ : Matrix (Fin 2) (Fin 2) K} (hγ :
    γ.det ≠ 0) :
    val (F.w332864 x R (X.w324956 γ _)) ≤ X.v857391 := by
  obtain ⟨c, hR, hc⟩ := F.v153612 hx
  subst hR
  rw [← F.w946286 (-x)]
  refine (w919496.w472769 (F.w053260 fun n z hz hz' => ?_)).trans (w657597.w304464 hγ X c).le
  obtain ⟨s, w340300, hs, rfl⟩ := w433111.1 hz
  by_cases hn : -(c.R : ℤ) ≤ n ∧ n ≤ c.R
  swap
  · rw [Set.eq_empty_of_forall_notMem (s := {k | (-x) k = n}) fun k hk => hn ?_, F.w905149]
    · exact Submodule.zero_mem _
    · have := abs_le.1 (hx k); simp only [Set.mem_ofPred_eq, Pi.neg_apply] at hk; omega
  set j : Fin (2 * c.R + 1) := ⟨(c.R + n).toNat, by omega⟩ with w882727
  have hj : ((j : ℕ) : ℤ) = c.R + n := by simp only [w882727]; omega
  have comp : ∀ (i : Fin (2 * c.R + 1)) (A : Set I), (∀ k ∈ A, x k = c.R - (i : ℕ)) →
      F.p A (∑ i' : Fin (2 * c.R + 1), F.p {k | x k = c.R - (i' : ℕ)} (s i')) = F.p A (s i) := by
    intro i A hA
    rw [map_sum, Finset.sum_eq_single i (fun i' _ hi' => F.w400189 (F.w786214 _ _) fun k hk hk' =>
        hi' (Fin.ext (by have := hA k hk'; simp only [Set.mem_ofPred_eq] at hk; omega))) (by simp),
            F.w529629]
    exact F.w686579 (F.w191126.2 (F.w501560 _)) fun k _ => ⟨fun h => h.1, fun h => ⟨h, hA k h⟩⟩
  rw [comp j _ fun k hk => by simp only [Set.mem_ofPred_eq, Pi.neg_apply] at hk; omega]
  rw [F.w686579 (F.w191126.2 (F.w501560 (s j))) (B' := {k | x k = c.R - (j : ℕ)}) fun k _ => by
    simp only [Set.mem_ofPred_eq, Pi.neg_apply]; omega]
  refine w319274 (le_iSup (fun j : Fin (2 * c.R + 1) => X.v382616 γ c.z c.R j ⊓ c.z'.step (j - c.R)) j)
    ((hc.w549712 X γ j).2 ⟨s, w340300, fun i => ?_, rfl⟩)
  split_ifs with hij
  · have h0 : F.p {k | x k = c.R - (i : ℕ)}
        (∑ i' : Fin (2 * c.R + 1), F.p {k | x k = c.R - (i' : ℕ)} (s i')) = 0 :=
      F.w400189 hz' fun k hk hk' => by
        simp only [Set.mem_ofPred_eq, Pi.neg_apply] at hk hk'; omega
    rw [comp i {k | x k = c.R - (i : ℕ)} fun k hk => hk] at h0
    exact F.w158438 (hs i) h0 (by tiles)
  · simpa using hs i
theorem w586146 {R : ℕ} (hx : ∀ k, |x k| ≤ R) (X : w657597 M) (Λ : w143928 K) (s₀ : OnePoint K)
    {w : I → ℤ} (hw : ∀ k, 0 ≤ w k ∧ w k < Λ.q) {c : w904492.v174840 M}
    (hc : F.v208099 c fun k => Λ.q * x k + w k) :
    (X.pull Λ).w467236 (w004295 s₀) c =
      F.w779923 (-x) (F.w779923 w (F.w332864 x R (X.w324956 (w004295 (Λ.up 1 s₀)) _))) := by
  have hq := Λ.q_pos
  have w557112 : ∀ t : OnePoint K, (w004295 t).det ≠ 0 := fun t => by
    rw [w554659]; exact one_ne_zero
  have hy : ∀ k, |Λ.q * x k + w k| ≤ ((Λ.q * R + (Λ.q - 1) : ℕ) : ℤ) := fun k => by
    have h1 := abs_le.1 (hx k)
    have h2 := hw k
    have h3 : (Λ.q : ℤ) * -R ≤ Λ.q * x k := mul_le_mul_of_nonneg_left h1.1 (by positivity)
    have h4 : (Λ.q : ℤ) * x k ≤ Λ.q * R := mul_le_mul_of_nonneg_left h1.2 (by positivity)
    rw [abs_le]; push_cast [Nat.cast_sub (show 1 ≤ Λ.q from hq)]; constructor <;> nlinarith
  obtain ⟨c', hR', hc'⟩ := F.v153612 hy
  obtain ⟨hz, hz'⟩ := hc.eq hc'
  rw [← w657597.w535311 (w557112 s₀) (X.pull Λ) c (w557112 s₀) (a := 1) (by simp) c' 0 (by rw [hz,
      Int.cast_zero, w560912.w352774])
    (by rw [hz', Int.cast_zero, neg_zero, w560912.w352774])]
  refine w919496.w088851 ?_ ?_
  swap
  · rw [F.w946286, F.w946286]
    refine (w255336 hx X (w557112 _)).trans (le_of_eq ?_)
    rw [← (w657597.w101167 X Λ).1]
    exact (w657597.w304464 (w557112 s₀) (X.pull Λ) c').symm
  refine iSup_le fun j => w876561 fun v w573381 => ?_
  obtain ⟨s, w340300, hs, rfl⟩ := (hc'.w549712 (X.pull Λ) (w004295 s₀) j).1 w573381
  rw [w657597.w144339] at w340300
  have w913026 : ((c'.R : ℕ) : ℤ) = Λ.q * R + Λ.q - 1 := by
    rw [hR']; push_cast [Nat.cast_sub (show 1 ≤ Λ.q from hq)]; ring
  obtain ⟨w277002, ρ', w694965, hj⟩ : ∃ w277002 ρ', ρ' < Λ.q ∧ (j : ℕ) = Λ.q * w277002 + ρ' :=
    ⟨_, _, Nat.mod_lt _ hq, (Nat.div_add_mod _ _).symm⟩
  have w441847 : ∀ k, (Λ.q : ℤ) * x k + w k = (c'.R : ℤ) - (j : ℕ) ↔
      x k = R - w277002 ∧ w k = Λ.q - 1 - ρ' := by
    intro k
    have e : (c'.R : ℤ) - (j : ℕ) = Λ.q * ((R : ℤ) - w277002) + (Λ.q - 1 - ρ') := by
      rw [w913026, hj]; push_cast; ring
    rw [e]
    have h1 := w087713 (r := Λ.q) (a := (R : ℤ) - w277002) (u := Λ.q - 1 - ρ') (x := x k) (w := w k)
      (by omega) (by omega) (hw k).1 (hw k).2
    have h2 := w087713 (r := Λ.q) (a := x k) (u := w k) (x := (R : ℤ) - w277002) (w := Λ.q - 1 - ρ')
      (hw k).1 (hw k).2.le (by omega) (by omega)
    constructor
    · intro h; have := h1.1 h.symm.le; have := h2.1 h.le; omega
    · rintro ⟨h, h'⟩; rw [h, h']
  by_cases hb : w277002 < 2 * R + 1
  swap
  · rw [F.w400189 (F.w191126.2 (F.w501560 (s j))) fun k _ hk => ?_]
    · exact Submodule.zero_mem _
    · have := (w441847 k).1 hk; have := abs_le.1 (hx k); omega
  let w899098 : Fin (2 * R + 1) → Fin (2 * c'.R + 1) := fun b => ⟨Λ.q * b + ρ', by
    have hb' : ((b : ℕ) : ℤ) ≤ 2 * R := by omega
    have h1 : ((Λ.q * b + ρ' : ℕ) : ℤ) < 2 * (c'.R : ℤ) + 1 := by
      have h0 : (0 : ℤ) ≤ Λ.q := by positivity
      push_cast; rw [w913026]; nlinarith [mul_le_mul_of_nonneg_left hb' h0]
    exact_mod_cast h1⟩
  have hix : ∀ b, ((w899098 b : Fin _) : ℕ) = Λ.q * b + ρ' := fun b => rfl
  have hlt : ∀ b : Fin (2 * R + 1), (w899098 b : ℕ) < (j : ℕ) ↔ (b : ℕ) < w277002 := fun b => by
    rw [hix, hj]; constructor <;> intro h <;> nlinarith
  have ht := w754677 X (w557112 _) w694965 (m := 2 * R + 1) (by
    have h1 : ((Λ.q * (2 * R + 1) + ρ' : ℕ) : ℤ) < (2 * c'.R + 1 : ℕ) + Λ.q := by
      push_cast; rw [w913026]; nlinarith
    exact_mod_cast h1) w340300 w899098 hix
  have w158275 : ∀ (b : Fin (2 * R + 1)) k, k ∈ {k | (c'.R : ℤ) - ((w899098 b : ℕ) : ℤ) +
      (if (w899098 b : ℕ) < (j : ℕ) then 1 else 0) ≤ Λ.q * x k + w k} →
      (R : ℤ) - (b : ℕ) ≤ x k ∧
        (x k = R - (b : ℕ) → (Λ.q - 1 - ρ' : ℤ) + (if (b : ℕ) < w277002 then 1 else 0) ≤ w k) := by
    intro b k hk
    simp only [Set.mem_ofPred_eq, hlt] at hk
    have e : (c'.R : ℤ) - ((w899098 b : ℕ) : ℤ) = Λ.q * ((R : ℤ) - (b : ℕ)) + (Λ.q - 1 - ρ') := by
      rw [w913026, hix]; push_cast; ring
    rw [e, add_assoc] at hk
    have hwk := hw k
    split_ifs at hk ⊢
    · have := (w087713 (r := Λ.q) (a := (R : ℤ) - (b : ℕ)) (u := Λ.q - 1 - ρ' + 1)
        (x := x k) (w := w k) (by omega) (by omega) hwk.1 hwk.2).1 hk
      omega
    · have := (w087713 (r := Λ.q) (a := (R : ℤ) - (b : ℕ)) (u := Λ.q - 1 - ρ' + 0)
        (x := x k) (w := w k) (by omega) (by omega) hwk.1 hwk.2).1 hk
      omega
  set u := ∑ b : Fin (2 * R + 1), F.p {k | x k = R - (b : ℕ)} (s (w899098 b)) with w428303
  have hu : u ∈ v602622 (F.w332864 x R (X.w324956 (w004295 (Λ.up 1 s₀)) (2 * R + 1))) :=
    w433111.2 ⟨fun b => s (w899098 b), ht, fun b => w319274 (F.w689939 fun k hk => (w158275 b k hk).1)
      (hs (w899098 b)), rfl⟩
  have hu1 : u ∈ v602622 (F.E {k | (Λ.q - 1 - ρ' : ℤ) ≤ w k}) :=
    Submodule.sum_mem _ fun b _ => F.w202270 (hs (w899098 b)) fun k hk hk' => by
      have := (w158275 b k hk).2 hk'
      simp only [Set.mem_ofPred_eq]
      split_ifs at this <;> omega
  have hu2 : F.p {k | w k = Λ.q - 1 - ρ'} u ∈ v602622 (F.E {k | -((R : ℤ) - w277002) ≤ (-x) k}) := by
    rw [w428303, map_sum]
    refine Submodule.sum_mem _ fun b _ => ?_
    rw [F.w529629]
    refine F.w202270 (hs (w899098 b)) fun k hk hk' => ?_
    obtain ⟨h1, h2⟩ := hk'
    have := (w158275 b k hk).2 h2
    simp only [Set.mem_ofPred_eq, Pi.neg_apply] at h1 h2 ⊢
    split_ifs at this <;> omega
  have hfin := w357954 (f := -x) (n := -((R : ℤ) - w277002)) 
    (w357954 (f := w) (n := Λ.q - 1 - ρ') hu hu1) hu2
  convert hfin using 1
  rw [w428303, map_sum, map_sum, Finset.sum_eq_single ⟨w277002, hb⟩ (fun b _ hb' => ?_) (by simp)]
  · rw [F.w529629, F.w529629, show w899098 ⟨w277002, hb⟩ = j from Fin.ext (by rw [hix]; exact hj.symm)]
    refine F.w686579 (F.w191126.2 (F.w501560 _)) fun k _ => ?_
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Pi.neg_apply]
    rw [w441847 k]
    constructor <;> intro h <;> omega
  · rw [F.w529629, F.w529629, F.w400189 (F.w191126.2 (F.w501560 _)) fun k _ hk => ?_]
    obtain ⟨⟨h1, -⟩, h3⟩ := hk
    simp only [Set.mem_ofPred_eq, Pi.neg_apply] at h1 h3
    exact hb' (Fin.ext (by simp only; omega))
end w478601
end w357961.w080701.v687446
