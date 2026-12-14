import P.M40568

set_option autoImplicit false
noncomputable section
namespace w581521.w380013.w559729
open Matrix X
open w476069.w413174 (w147120)

theorem w241374 {p : ℕ} {e : Loc p} {b h h'} (s : e.w660190 h h') (N : ℕ) : e.w660190 (e.w539019 b N h) (e.w539019 b N h') := by
  induction N with
  | zero => exact s
  | succ N ih =>
    obtain ⟨k, m, q⟩ := ih
    exact ⟨k.map e.σ, w147120 e.σ.toRingHom v224196 (fun a h => (e.w836620 ⟨a, h⟩).2) m, by rw [Loc.w539019, Loc.w539019, q, Matrix.map_mul, mul_assoc]⟩
theorem w315660 {p : ℕ} {e : Loc p} {h h' h''} (s : e.w660190 h h') (t : e.w660190 h' h'') : e.w660190 h h'' :=
  let ⟨_, m, q⟩ := s
  let ⟨_, m', q'⟩ := t
  ⟨_, mul_mem m m', by rw [q', q, mul_assoc]⟩
set_option maxHeartbeats 1000000 in
theorem w045498 (k : w820043 w613442) (psi : w600981) (w370625 : w030628) (w754461 : w513712) (w042884 : w049651) (w165869 : w874511) (w000942 : w597563) (tow : w111595) (w430035 : w230509) (w754151 : w397094)
    (w931860 : w823943) (w019956 : w953919) (w077422 : w511265) : w278467 := fun D 𝒞 g s => by
  obtain ⟨c, c0, u⟩ := w077422 D 𝒞 g s
  obtain ⟨c', -, v⟩ := (k.v873474 (w820043.v873474 psi ((w634623 w370625).v873474 ((w634623 w754461).v873474 (w820043.v873474 w042884 (w820043.v873474 w165869 (w820043.v873474 w000942 (w820043.v873474 tow (w820043.v873474 w430035
    (w820043.v873474 w754151 (w820043.v873474 w931860 w019956))))))))))) D 𝒞 g s
  refine ⟨c + c', by omega, fun p _ e t l => ?_⟩
  obtain ⟨J, ok, ⟨-, ⟨r⟩⟩, ⟨_, w754461⟩, w042884, w165869, w000942, tow, w430035, w754151, w931860, w019956⟩ := v p e t (by omega)
  have w419095 : ∀ {P Q : w300491 e}, w625294 P Q → w625294 Q P := fun n => (w042884.1 _ _ n).1
  have tr : ∀ {P Q T : w300491 e}, w625294 P Q → w625294 Q T → w625294 P T := fun n m => (w042884.1 _ _ n).2.1 _ (.inl m)
  have w942729 : ∀ {P Q : w300491 e} {h b h' b'}, w704268 P h b → w704268 Q h' b' → w625294 P Q → b = b' ∧ e.w660190 h h' := fun a b n =>
    ((w042884.2 _ _ _ a).2.2.2.2.1 _ _ _ b).1 n
  have w833695 : ∀ {h h'}, e.w660190 h h' → e.w660190 h' h := fun ⟨_, m, q⟩ => ⟨_, (J.w327204 m).1, by rw [q, mul_assoc, (J.w763547 (w674759 m)).1, mul_one]⟩
  refine ⟨w744239 r, fun N P h b h' m x z => ?_, ?_, ?_, ?_, ?_, ?_, fun N P h b h' Q Λ Δ Δ' m y x x' => ?_⟩
  · obtain ⟨k, mk, G', w'⟩ := (w754461 r ⊤ b).1 h' x
    have f : w196953 P h b := ⟨1, one_mem _, w801746.2 (w752984 (v585129 e.μ).zero_mem _), (mul_one h).symm ▸ m⟩
    obtain ⟨G, w⟩ := J.w171003 f
    obtain ⟨k', rfl, -⟩ := (J.w327204 mk).2
    obtain ⟨U, U', V, w974190, -⟩ := (w754461 r ⊤ b).2.2 N h _ G G' ((w754461 r ⊤ b).2.1 h G w (J.w639232 w042884 f)) w w' fun i j => by
      rw [← mul_assoc, mul_apply, Finset.mul_sum]
      exact sum_mem fun q _ => mul_assoc (_ : e.K) _ _ ▸ mul_mem (z i q) (k' q j).2
    obtain ⟨Q, st⟩ := (tow r ok N ⟨b, h, _, U, U', V, w974190⟩ P f).1
    obtain ⟨_, -, -, w246276⟩ := id st.2.1
    exact ⟨Q, _, P, Q, (w042884.2 _ _ _ m).1, (w042884.2 _ _ _ w246276).1, ⟨_, w246276⟩, ⟨_, mk, rfl⟩, st⟩
  · rintro N P h b h' Q m ⟨𝔞, P₁, Q₁, n, n', ⟨h'', w246276⟩, s, ⟨_, -, -, m₁⟩, ⟨k, mk, -, m₂⟩, -⟩
    obtain rfl := (w942729 m m₁ n).1
    exact ⟨h'', w246276, w315660 (w241374 s N) (w315660 ⟨k, mk, rfl⟩ (w942729 m₂ w246276 n').2)⟩
  · rintro N P P' h' h'' Q Q' ⟨𝔞, P₁, Q₁, n, n', -, s, st⟩ ⟨𝔟, P₂, Q₂, o, o', -, s', st'⟩ q sl
    have w951349 := tr (tr (w419095 n) q) o
    obtain ⟨_, -, -, m₁⟩ := id st.1
    obtain ⟨_, -, -, m₂⟩ := id st'.1
    obtain ⟨k, mk, -, m₃⟩ := id st.2.1
    have w779527 := (w942729 m₁ m₂ w951349).1
    obtain ⟨_, G', _, -, w', -⟩ := 𝔟.ok
    rw [← w779527] at w'
    have s₂ := w315660 (w315660 (w833695 s) sl) s'
    obtain ⟨Q₃, n₃, f₃⟩ := (w000942 Q₁ _ _).2 _ _ m₃ (w315660 (w833695 ⟨k, mk, rfl⟩) (w241374 s₂ N)) (((w000942 _ _ _).1 st.1).2.2.2 N _ _ w')
    obtain ⟨𝔠, e1, e2, w694113, sc⟩ := w754151 r ok N 𝔞 _ _ P₂ Q₃ 𝔟.h 𝔟.h' G' st w951349 n₃ (w779527 ▸ st'.1) w' s₂ f₃
    exact tr ((w042884.1 _ _ (tr (w419095 n') n₃)).2.1 _ (.inr ((tow r ok N 𝔟 P₂ st'.1).2 _ _ (w430035 r ok N 𝔠 𝔟 _ _ (e1.trans w779527) e2 w694113 sc) st'))) o'
  · rintro N P h' Q η m ⟨𝔞, P₁, Q₁, n, n', ⟨_, w246276⟩, s, st⟩
    exact ⟨𝔞, _, _, (w042884.1 _ _ n).2.2.1 η m, (w042884.1 _ _ n').2.2.1 η m, ((w042884.2 _ _ _ w246276).2.2.1 η m).imp fun _ h => h.1, s,
      (w931860 r ok N 𝔞 _ _ st).1 η m⟩
  · rintro N P h' Q g m ⟨𝔞, P₁, Q₁, n, n', ⟨_, w246276⟩, ⟨k, mk, s⟩, st⟩
    obtain ⟨𝔟, e1, e2, w582664⟩ := (w931860 r ok N 𝔞 _ _ st).2 g m
    exact ⟨𝔟, _, _, (w042884.1 _ _ n).2.2.2.1 g, (w042884.1 _ _ n').2.2.2.1 g, ⟨_, e1 ▸ (w042884.2 _ _ _ w246276).2.2.2.1 g m⟩,
      ⟨k, mk, by rw [e2, s, mul_assoc]⟩, w582664⟩
  · rintro N P h' Q P' Q' ⟨𝔞, P₁, Q₁, n, n', ⟨_, w246276⟩, ⟨k, mk, s⟩, st⟩ cp w729349
    have w391106 := w165869 1
    simp only [pow_one] at w391106
    obtain ⟨_, -, -, -, _, _, a₁, -⟩ := id st.1
    obtain ⟨_, -, -, -, _, _, a₂, -⟩ := id st.2.1
    obtain ⟨P₂, c₁⟩ := (w391106 P₁).1 _ _ _ a₁
    obtain ⟨Q₂, c₂⟩ := (w391106 Q₁).1 _ _ _ a₂
    obtain ⟨𝔟, e1, e2, w582664⟩ := w019956 r N 𝔞 _ _ _ _ st c₁ c₂
    exact ⟨𝔟, P₂, Q₂, (((w391106 P).2 _ cp).1 _ _ c₁).2.2 n, (((w391106 Q₁).2 _ c₂).1 _ _ w729349).2.2 n', ⟨_, e1 ▸ ((w391106 Q).2 _ w729349).2.2.2.2 _ _ w246276⟩,
      ⟨k.map e.σ, w147120 e.σ.toRingHom v224196 (fun a h => (e.w836620 ⟨a, h⟩).2) mk, by rw [e2, s, Matrix.map_mul]⟩, w582664⟩
  obtain ⟨U, U', ev, w521630, g, ⟨a1, a2, a3, -, w560602⟩, ⟨w747348, w583709, w462446, -, w810668⟩, z⟩ := u p e t (by omega) r ok N P h b h' Q Λ Δ Δ' m y x x'
  have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have q : (0 : ℝ) < c * p ^ (N + 1) := by positivity
  have q' : (c : ℝ) * p ^ (N + 1) ≤ (c + c' : ℕ) * p ^ (N + 1) := by gcongr; omega
  have le := Real.rpow_le_rpow_of_exponent_le p1.le (show -1 / (c * p ^ (N + 1) : ℝ) ≤ -1 / ((c + c' : ℕ) * p ^ (N + 1)) by
    rw [neg_div, neg_div]; exact neg_le_neg (one_div_le_one_div_of_le q q'))
  have lt := Real.rpow_lt_one_of_one_lt_of_neg p1 (div_neg_of_neg_of_pos neg_one_lt_zero (q.trans_le q'))
  exact ⟨U, U', ev, w521630, g, ⟨a1, a2, fun i => (a3 i).trans le, lt, w560602⟩, ⟨w747348, w583709, fun i => (w462446 i).trans le, lt, w810668⟩, z⟩

end w581521.w380013.w559729
