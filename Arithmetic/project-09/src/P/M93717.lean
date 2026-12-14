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
    s ∈ (w264436 A).1 ↔ ∀ j, s j ∈ v602622 (A j) := w380618 A s
theorem w435285 {n : ℕ} (j : Fin n) {S : M.Sub (Fin n)} {y : M.W} :
    y ∈ v602622 (S.map (v724479 K n j)) ↔ ∃ s ∈ S.1, s j = y := by
  have e : ∀ s : Fin n → M.W, v089970 M.W (v724479 K n j) s = fun _ => s j := fun s =>
    w357961.w216599 (fun _ => j) (v724479 K n j) (fun _ => ite_eq_left rfl)
      (fun _ _ h => ite_eq_right fun e => h (Fin.ext e)) s
  simp only [w963079, v747052.Sub.v501117, e]
  exact exists_congr fun s => and_congr_right fun _ => ⟨fun h => congrFun h (), fun h => funext fun _ => h⟩

theorem w354074 (X : w657597 M) {u : M.tov747052.w775052} (hu : u * u = u) (hX : ∀ e, (X.b e).v240138 u.1)
    (γ : Matrix (Fin 2) (Fin 2) K) (q : ℕ) : (X.w324956 γ q).v240138 u.1 := by
  refine (v747052.Sub.w435253 hu _).1 (le_antisymm (iSup_le fun e => ?_) (sup_le inf_le_left inf_le_left))
  have st : (((X.b e).v663963 (w741098 γ e)).map (trunc K q e)).v240138 u.1 := by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨_, v747052.Sub.v205885.2 (v747052.w552759 u.1 _ s ▸ hX e _ hs), v747052.w552759 u.1 _ s⟩
  have le : ((X.b e).v663963 (w741098 γ e)).map (trunc K q e) ≤ X.w324956 γ q :=
    le_iSup (fun e => ((X.b e).v663963 (w741098 γ e)).map (trunc K q e)) e
  exact ((v747052.Sub.w435253 hu _).2 st).le.trans (sup_le_sup (inf_le_inf_right _ le) (inf_le_inf_right _ le))

theorem w754677 (X : w657597 M) {γ : Matrix (Fin 2) (Fin 2) K} (hγ : γ.det ≠ 0) {r ρ n m : ℕ} (hρ : ρ < r)
    (hm : r * m + ρ < n + r) {s : Fin n → M.W} (hs : s ∈ (w889322.pull r (X.w324956 γ) n).1) (w899098 : Fin m → Fin n)
    (hix : ∀ b, (w899098 b : ℕ) = r * b + ρ) : (fun b => s (w899098 b)) ∈ (X.w324956 γ m).1 := by
  have hr : 0 < r := by omega
  have hL : m ≤ (n + r - 1 - ρ) / r := (Nat.le_div_iff_mul_le hr).2 (by rw [mul_comm]; omega)
  have lt : ∀ b : Fin ((n + r - 1 - ρ) / r), r * b + ρ < n := fun b => by
    have := (Nat.le_div_iff_mul_le hr).1 (Nat.succ_le_of_lt b.2)
    rw [Nat.succ_mul, mul_comm] at this
    omega
  have h₁ := v747052.Sub.v205885.1 ((iInf_le (fun ρ : Fin r => (X.w324956 γ _).v663963 (v918387 K r ρ n)) ⟨ρ, hρ⟩ :) hs)
  rw [w357961.w216599 (fun b => (⟨_, lt b⟩ : Fin n)) (v918387 K r ρ n) (fun _ => ite_eq_left rfl)
    fun _ _ h => ite_eq_right fun e => h (Fin.ext e)] at h₁
  rw [← X.w147143 hγ hL]
  refine ⟨_, h₁, ?_⟩
  rw [w357961.w216599 (Fin.castLE hL) (trunc K _ _) (fun _ => ite_eq_left rfl)
    fun _ _ h => ite_eq_right fun e => h (Fin.ext e.symm)]
  exact funext fun b => congrArg s (Fin.ext (hix b).symm)

theorem w087713 {r a u x w : ℤ} (hu : 0 ≤ u) (hu' : u ≤ r) (hw : 0 ≤ w) (hw' : w < r) :
    r * a + u ≤ r * x + w ↔ a < x ∨ a = x ∧ u ≤ w := by
  rcases lt_trichotomy a x with h | rfl | h
  · exact iff_of_true (by nlinarith) (.inl h)
  · simp
  · exact iff_of_false (by nlinarith) (by omega)

namespace w478601
variable {F : w478601 M I} {x : I → ℤ}
theorem v208099.w549712 {c : w904492.v174840 M} {f : I → ℤ} (hc : F.v208099 c f) (X : w657597 M) (γ : Matrix (Fin 2) (Fin 2) K)
    (j : Fin (2 * c.R + 1)) {y : M.W} : y ∈ v602622 (X.v382616 γ c.z c.R j ⊓ c.z'.step (j - c.R)) ↔
      ∃ s ∈ (X.w324956 γ (2 * c.R + 1)).1, (∀ i : Fin (2 * c.R + 1),
        s i ∈ v602622 (F.E {k | (c.R : ℤ) - (i : ℕ) + (if (i : ℕ) < j then 1 else 0) ≤ f k})) ∧
        F.p {k | f k = c.R - (j : ℕ)} (s j) = y := by
  have e₁ : ∀ i : Fin (2 * c.R + 1), c.z.step (c.R - i + if (i : ℕ) < j then 1 else 0) =
      F.E {k | (c.R : ℤ) - (i : ℕ) + (if (i : ℕ) < j then 1 else 0) ≤ f k} := fun i => by
    rw [← hc.v791119]; congr 1; split_ifs <;> simp
  have e₂ : c.z.step (c.R - j + 1) = F.E {k | (c.R : ℤ) - (j : ℕ) + 1 ≤ f k} := by rw [← hc.v791119]; simp
  have e₃ : c.z'.step (j - c.R) = F.E {k | f k ≤ (c.R : ℤ) - (j : ℕ)} := by rw [← hc.w979995]; simp
  simp only [w657597.v382616, e₁, e₂, e₃, w362631, w039789, w435285]
  constructor
  · rintro ⟨⟨_, ⟨s, ⟨hs, hs'⟩, rfl⟩, v, w573381, e⟩, hy⟩
    have hj := w158212.1 hs' j
    rw [ite_eq_right (lt_irrefl _)] at hj
    refine ⟨s, hs, w158212.1 hs', ?_⟩
    rw [← F.w191126.1 hy, ← e, map_add, w400189 w573381 (B := {k | f k ≤ c.R - (j : ℕ)}) (by tiles), add_zero]
    exact w686579 hj (by tiles)
  · rintro ⟨s, hs, hs', rfl⟩
    have hj := hs' j
    rw [ite_eq_right (lt_irrefl _)] at hj
    refine ⟨⟨s j, ⟨s, ⟨hs, w158212.2 hs'⟩, rfl⟩, -F.p (Set.univ ∩ {k | f k = c.R - (j : ℕ)}ᶜ) (s j),
      Submodule.neg_mem _ (w202270 hj (by tiles)), ?_⟩, w202270 hj (by tiles)⟩
    have := F.w437354 Set.univ {k | f k = c.R - (j : ℕ)} (s j)
    rw [Set.univ_inter, w501560] at this
    exact add_neg_eq_iff_eq_add.2 this.symm

variable (F x) in
def w332864 (R : ℕ) (J : M.Sub (Fin (2 * R + 1))) : M.Sub Unit :=
  (((J ⊓ w264436 fun i : Fin (2 * R + 1) => F.E {k | (R : ℤ) - (i : ℕ) ≤ x k}) ⊔
    w264436 fun i : Fin (2 * R + 1) => F.E {k | (R : ℤ) - (i : ℕ) < x k}) ⊓
    w264436 fun i : Fin (2 * R + 1) => F.E {k | x k ≤ (R : ℤ) - (i : ℕ)}).map fun _ _ => 1
theorem w433111 {R : ℕ} {J : M.Sub (Fin (2 * R + 1))} {y : M.W} : y ∈ v602622 (F.w332864 x R J) ↔
    ∃ s ∈ J.1, (∀ i : Fin (2 * R + 1), s i ∈ v602622 (F.E {k | (R : ℤ) - (i : ℕ) ≤ x k})) ∧
      ∑ i : Fin (2 * R + 1), F.p {k | x k = R - (i : ℕ)} (s i) = y := by
  constructor
  · rintro ⟨t, ⟨ht, ht'⟩, e⟩
    obtain ⟨s, ⟨hs, hs'⟩, v, w573381, rfl⟩ := v747052.Sub.v041526.1 ht
    refine ⟨s, hs, w158212.1 hs', Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (congrFun e ())⟩
    rw [one_smul, ← F.w191126.1 (w158212.1 ht' i), Pi.add_apply, map_add,
      w400189 (w158212.1 w573381 i) (B := {k | x k ≤ R - (i : ℕ)}) (by tiles), add_zero]
    exact w686579 (w158212.1 hs' i) (by tiles)
  · rintro ⟨s, hs, hs', rfl⟩
    refine ⟨fun i => F.p {k | x k = R - (i : ℕ)} (s i), ⟨v747052.Sub.v041526.2 ⟨s, ⟨hs, w158212.2 hs'⟩,
      fun i => -F.p (Set.univ ∩ {k | x k = R - (i : ℕ)}ᶜ) (s i), w158212.2 fun i =>
        Submodule.neg_mem _ (w202270 (hs' i) (by tiles)), funext fun i => ?_⟩,
      w158212.2 fun i => w202270 (hs' i) (by tiles)⟩, funext fun _ => ?_⟩
    swap
    · exact (w830422 _ _ _).trans (Finset.sum_congr rfl fun _ _ => one_smul _ _)
    have := F.w437354 Set.univ {k | x k = R - (i : ℕ)} (s i)
    rw [Set.univ_inter, w501560] at this
    exact add_neg_eq_iff_eq_add.2 this.symm
theorem w652548 {R : ℕ} {J : M.Sub (Fin (2 * R + 1))} {h : I → ℤ} (w513829 : ∀ m, J.v240138 (F.p {k | h k = m})) :
    F.w441683 h (F.w332864 x R J) := by
  intro m _ hw
  obtain ⟨s, hs, hs', rfl⟩ := w433111.1 hw
  refine w433111.2 ⟨_, w513829 m s hs, fun i => w202270 (hs' i) fun _ hk _ => hk, ?_⟩
  simp only [map_sum, w529629, Set.inter_comm]

theorem w255336 {R : ℕ} (hx : ∀ k, |x k| ≤ R) (X : w657597 M) {γ : Matrix (Fin 2) (Fin 2) K} (hγ : γ.det ≠ 0) :
    val (F.w332864 x R (X.w324956 γ _)) ≤ X.v857391 := by
  obtain ⟨c, rfl, hc⟩ := F.v153612 hx
  rw [← w657597.w304464 hγ X c, ← F.w946286 (-x)]
  refine w919496.w472769 (w053260 fun n _ hz hz' => ?_)
  obtain ⟨s, hs, hs', rfl⟩ := w433111.1 hz
  have comp : ∀ i : Fin (2 * c.R + 1), F.p {k | x k = c.R - (i : ℕ)}
      (∑ i : Fin (2 * c.R + 1), F.p {k | x k = c.R - (i : ℕ)} (s i)) = F.p {k | x k = c.R - (i : ℕ)} (s i) := by
    intro i
    rw [map_sum, Finset.sum_eq_single i (fun l _ hl => w400189 (F.w786214 _ _) ?_) (by simp), w529629, Set.inter_self]
    have := Fin.val_ne_of_ne hl
    tiles
  by_cases hn : |n| ≤ c.R
  · have hn' := abs_le.1 hn
    let j : Fin (2 * c.R + 1) := ⟨(n + c.R).toNat, by omega⟩
    have hj : ((j : ℕ) : ℤ) = n + c.R := Int.toNat_of_nonneg (by omega)
    refine w319274 (le_iSup _ j) ((hc.w549712 X γ j).2 ⟨s, hs, fun i => ?_, ?_⟩)
    · split_ifs with hi
      · exact w158438 (hs' i) ((comp i).symm.trans (w400189 hz' (by tiles))) (by tiles)
      · simpa using hs' i
    · exact (comp j).symm.trans (w686579 hz' (by tiles))
  · rw [w400189 hz' (B := {k | (-x) k = n}) fun k _ hk => hn (by rw [← show -x k = n from hk, abs_neg]; exact hx k)]
    exact Submodule.zero_mem _

theorem w586146 {R : ℕ} (hx : ∀ k, |x k| ≤ R) (X : w657597 M) (Λ : w143928 K) (s₀ : OnePoint K) {w : I → ℤ}
    (hw : ∀ k, 0 ≤ w k ∧ w k < Λ.q) {c : w904492.v174840 M} (hc : F.v208099 c fun k => Λ.q * x k + w k) :
    (X.pull Λ).w467236 (w004295 s₀) c = F.w779923 (-x) (F.w779923 w (F.w332864 x R (X.w324956 (w004295 (Λ.up 1 s₀)) _))) := by
  have det : ∀ s : OnePoint K, (w004295 s).det ≠ 0 := fun s => by rw [w554659]; exact one_ne_zero
  obtain ⟨r, hr⟩ : ∃ r, Λ.q = r + 1 := Nat.exists_eq_succ_of_ne_zero Λ.q_pos.ne'
  obtain ⟨d, hR, hd⟩ := F.v153612 (f := fun k => Λ.q * x k + w k) (R := Λ.q * R + r) fun k => by
    have h₁ := abs_le.1 (hx k)
    have h₂ := hw k
    rw [hr] at h₂ ⊢
    push_cast at h₂ ⊢
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  rw [w657597.w535311 (det s₀) _ d (det s₀) (one_smul K _).symm c 0 (by simpa using (hd.eq hc).1)
    (by simpa using (hd.eq hc).2)]
  refine w919496.w088851 (iSup_le fun j => w876561 fun y hy => ?_) ?_
  swap
  · rw [w946286, w946286, w322504.w230914 ((X.pull Λ).w467236 _ _), w657597.w304464 (det s₀), (X.w101167 Λ).1]
    exact w255336 hx X (det _)
  obtain ⟨s, hs, hs', rfl⟩ := (hd.w549712 _ _ j).1 hy
  obtain ⟨b₀, ρ, hρ, hj⟩ : ∃ b₀ ρ : ℕ, ρ < Λ.q ∧ (j : ℕ) = Λ.q * b₀ + ρ :=
    ⟨j / Λ.q, j % Λ.q, Nat.mod_lt _ Λ.q_pos, (Nat.div_add_mod _ _).symm⟩
  obtain ⟨u, hu⟩ : ∃ u : ℤ, u = r - ρ := ⟨_, rfl⟩
  have w499190 : ∀ b : ℕ, (d.R : ℤ) - (Λ.q * b + ρ : ℕ) = Λ.q * (R - b) + u := fun b => by rw [hR, hu]; push_cast; ring
  have lex : ∀ (a v : ℤ) k, u ≤ v → v ≤ u + 1 → (Λ.q * a + v ≤ Λ.q * x k + w k ↔ a < x k ∨ a = x k ∧ v ≤ w k) :=
    fun a v k h h' => w087713 (by omega) (by omega) (hw k).1 (hw k).2
  have top : {k | Λ.q * x k + w k = d.R - (j : ℕ)} = {k | x k = R - b₀ ∧ w k = u} := Set.ext fun k => by
    have h₁ := lex (R - b₀) u k le_rfl (by omega)
    have h₂ := lex (R - b₀) (u + 1) k (by omega) le_rfl
    simp only [Set.mem_ofPred_eq, hj, w499190]
    omega
  rw [top]
  by_cases hb : b₀ < 2 * R + 1
  swap
  · rw [w400189 (F.w191126.2 (F.w501560 _)) (B := {k | x k = R - b₀ ∧ w k = u}) fun k _ hk => by
      have := abs_le.1 (hx k)
      have := hk.1
      omega]
    exact Submodule.zero_mem _
  have lt : ∀ b : Fin (2 * R + 1), Λ.q * b + ρ < 2 * d.R + 1 := fun b => by
    have := Nat.mul_le_mul_left Λ.q (Nat.le_of_lt_succ b.2)
    rw [hR]; nlinarith
  let w899098 : Fin (2 * R + 1) → Fin (2 * d.R + 1) := fun b => ⟨_, lt b⟩
  have hf : ∀ b : Fin (2 * R + 1), s (w899098 b) ∈ v602622 (F.E {k | (R : ℤ) - (b : ℕ) < x k ∨
      (R : ℤ) - (b : ℕ) = x k ∧ u + (if (b : ℕ) < b₀ then 1 else 0) ≤ w k}) := fun b => by
    refine w319274 (w689939 fun k hk => (lex _ _ k (by split_ifs <;> omega) (by split_ifs <;> omega)).1 ?_) (hs' (w899098 b))
    have e : (w899098 b : ℕ) < j ↔ (b : ℕ) < b₀ := by
      rw [hj, add_lt_add_iff_right]; exact Nat.mul_lt_mul_left Λ.q_pos
    simpa only [Set.mem_ofPred_eq, e, w899098, w499190, add_assoc] using hk
  rw [w657597.w144339] at hs
  have w513829 := w754677 X (det _) hρ (m := 2 * R + 1) (by rw [hR]; nlinarith) hs w899098 fun _ => rfl
  have h₁ := w357954 (f := w) (n := u)
    ((w433111 (x := x)).2 ⟨_, w513829, fun b => w319274 (w689939 (by intro; tiles)) (hf b), rfl⟩)
    (Submodule.sum_mem _ fun b _ => w202270 (hf b) (by split_ifs <;> tiles))
  have h₂ := w357954 (f := -x) (n := -(R - b₀)) h₁ (by
    rw [map_sum]
    exact Submodule.sum_mem _ fun b _ => by rw [w529629]; exact w202270 (hf b) (by split_ifs <;> tiles))
  rw [map_sum, map_sum, Finset.sum_eq_single ⟨b₀, hb⟩ (fun b _ hb' => ?_) (by simp), w529629, w529629] at h₂
  · rw [show j = w899098 ⟨b₀, hb⟩ from Fin.ext hj]
    rwa [w686579 (F.w191126.2 (F.w501560 _)) (B := _ ∩ _ ∩ _) (B' := {k | x k = R - b₀ ∧ w k = u})] at h₂
    tiles
  · have : (b : ℕ) ≠ b₀ := fun e => hb' (Fin.ext e)
    rw [w529629, w529629]
    exact w400189 (hf b) (by tiles)
end w478601
end w357961.w080701.v687446
