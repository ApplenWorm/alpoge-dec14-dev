import P.M03780
noncomputable section
namespace w439130.w618655
namespace w132453
open MvPolynomial V.w052580 w824234 Encodable

theorem w027625.mono {V : Type} {b b' : ℕ} {R : (V → ℂ) → Prop} (h : w027625 b R) (hb : b ≤ b') : w027625 b' R :=
  let ⟨E, v, hE, hR⟩ := h; ⟨E, v, hE.trans hb, hR⟩

def w952187 (w837581 : ℕ → ℕ) : Prop := ∀ (β : Type) [Primcodable β] (l : List β) (b : ℕ), l.length ≤ b →
  (∀ a ∈ l, encode a ≤ b) → encode l ≤ w837581 b

theorem w469531 (V : Type) (p : Prop) :
    w027625 (encode ([[(false, [])]] : List v107705)) fun _ : V → ℂ => p := by
  by_cases hp : p
  · exact ⟨[], fun _ => none, by simp, fun y => ⟨fun _ => ⟨fun _ => 0, by simp⟩, fun _ => hp⟩⟩
  · refine ⟨[[(false, [])]], fun _ => none, le_rfl, fun y => ⟨fun h => absurd h hp, fun ⟨z, hz⟩ => ?_⟩⟩
    have := hz _ List.mem_cons_self
    simp [v107705.val] at this

theorem w770999 {N : List v107705 → List v107705} (hN : ∀ E x, ¬v922859 E x ↔ v922859 (N E) x) {w641763 : ℕ → ℕ}
    (w495959 : ∀ a b, encode a ≤ b → encode (N a) ≤ w641763 b) (V : Type) (R : (V → ℂ) → Prop) (b : ℕ)
    (h : w027625 b R) : w027625 (w641763 b) fun y => ¬R y := by
  obtain ⟨E, v, hE, hR⟩ := h
  exact ⟨N E, v, w495959 E b hE, fun y => (not_congr (hR y)).trans (hN E _)⟩

theorem w495360 {A : List (List v107705) → List v107705} (hA : ∀ L x, w070151 L x ↔ v922859 (A L) x) {w234091 : ℕ → ℕ}
    (w091380 : ∀ a b, encode a ≤ b → encode (A a) ≤ w234091 b) {w837581 : ℕ → ℕ} (w816495 : w952187 w837581)
    (V J : Type) [Finite J] (R : J → (V → ℂ) → Prop) (b : ℕ) (w513829 : Nat.card J ≤ b) (h : ∀ j, w027625 b (R j)) :
    w027625 (w234091 (w837581 b)) fun y => ∀ j, R j y := by
  classical
  choose E v hE hR using h
  let e : J ≃ Fin (Nat.card J) := Finite.equivFin J
  obtain ⟨L, hL⟩ : ∃ L, L = List.ofFn fun k : Fin (Nat.card J) => E (e.symm k) := ⟨_, rfl⟩
  let v' : ℕ → Option V := fun m =>
    if h : m.unpair.1 < Nat.card J then v (e.symm ⟨_, h⟩) m.unpair.2 else none
  refine ⟨A L, v', w091380 L _ (w816495 _ L b (by simpa [hL] using w513829) fun a ha => ?_), fun y => ?_⟩
  · rw [hL] at ha
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 ha
    exact hE _
  · have key : ∀ k (hk : k < Nat.card J),
        (v922859 (L.getD k []) fun i => (v' (Nat.pair k i)).elim 0 y) ↔ R (e.symm ⟨k, hk⟩) y := by
      intro k hk
      rw [hL, w526019 _ _ hk, hR]
      have : (fun i => (v' (Nat.pair k i)).elim 0 y) = fun i => (v (e.symm ⟨k, hk⟩) i).elim 0 y :=
        funext fun i => by simp [v', hk]
      rw [this]
    rw [← hA]
    unfold w070151
    have hlen : L.length = Nat.card J := by rw [hL, List.length_ofFn]
    simp only [hlen, List.mem_range]
    constructor
    · exact fun hy k hk => (key k hk).2 (hy _)
    · intro hy j
      have := (key (e j) (e j).2).1 (hy _ (e j).2)
      simpa using this

theorem w632186 (T : v483322) {w837581 : ℕ → ℕ} (w816495 : w952187 w837581) {Z : v107705 → List v107705}
    (w512847 : ∀ c x, aeval x (v107705.val (X : ℕ → MvPolynomial ℕ ℤ) c) = 0 ↔ v922859 (Z c) x) {w473129 : ℕ → ℕ}
    (w808668 : ∀ a b, encode a ≤ b → encode (Z a) ≤ w473129 b) (V : Type) (p : MvPolynomial V ℤ) (b : ℕ)
    (hp : w467944 p ≤ b) : w027625 (w473129 (w837581 (b + (w837581 (b * b + b) + 2) ^ 2))) fun y => aeval y p = 0 := by
  classical
  have w239942 : v596482 p ≤ b := by unfold w467944 at hp; unfold v596482; omega
  have w795580 : p.totalDegree ≤ b := by unfold w467944 at hp; omega
  let g : Fin p.vars.card → V := fun k => (p.vars.equivFin.symm k).1
  have gi : Function.Injective g := fun k k' h => p.vars.equivFin.symm.injective (Subtype.ext h)
  obtain ⟨q, hq⟩ := exists_rename_eq_of_vars_subset_range p g gi
    (fun a ha => ⟨p.vars.equivFin ⟨a, ha⟩, by simp [g]⟩)
  let φ : V → ℕ := fun a => if h : a ∈ p.vars then (p.vars.equivFin ⟨a, h⟩ : ℕ) else 0
  have hφg : φ ∘ g = Fin.val := funext fun k => by simp [φ, g]
  have hf : rename Fin.val q = rename φ p := by
    calc rename Fin.val q = rename (φ ∘ g) q := by rw [hφg]
      _ = rename φ (rename g q) := (rename_rename g φ q).symm
      _ = rename φ p := by rw [hq]
  obtain ⟨r, hr, hlen, w295639⟩ := (T.code [] []).2.2.2.2.2.2 (rename Fin.val q)
  let v : ℕ → Option V := fun k => if h : k < p.vars.card then some (g ⟨k, h⟩) else none
  refine ⟨Z r, v, w808668 r _ ?_, fun y => ?_⟩
  · have hn : p.vars.card ≤ b * b :=
      (w476203 p).trans (Nat.mul_le_mul w239942 w795580)
    have hfd : (rename Fin.val q).totalDegree ≤ b := by rw [hf]; exact (totalDegree_rename_le _ _).trans w795580
    have w573582 : r.length ≤ b := by
      rw [hlen]
      have := w355287 φ p
      rw [← hf] at this
      exact this.trans w239942
    refine w816495 _ r _ (by omega) fun m hm => ?_
    have hd := w295639 m hm
    have hml : m.2.length ≤ b := by
      have := le_totalDegree hd
      rw [show ((m.2 : Multiset ℕ).toFinsupp.sum fun _ e => e) = (m.2 : Multiset ℕ).toFinsupp.sum fun _ => id
        from rfl, Multiset.toFinsupp_sum_eq, Multiset.coe_card] at this
      omega
    have hmi : ∀ i ∈ m.2, encode i ≤ b * b + b := by
      intro i hi
      rw [encode_nat]
      have w573381 : i ∈ (rename Fin.val q).vars :=
        (mem_vars_iff_mem_support i).2 ⟨_, hd, by simpa [Multiset.toFinsupp_support] using hi⟩
      rw [hf] at w573381
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (vars_rename φ p w573381)
      have : φ a < p.vars.card := by simp only [φ, ha, dite_true]; exact Fin.isLt _
      omega
    have h2 := w816495 ℕ m.2 (b * b + b) (by nlinarith) hmi
    have h3 := w733823 m.1 m.2
    have h4 := w002913 m.1
    have h5 : (encode m.1 + encode m.2 + 1) ^ 2 ≤ (w837581 (b * b + b) + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have e : encode m = encode (m.1, m.2) := rfl
    omega
  · rw [← w512847 r]
    change aeval y p = 0 ↔ aeval (fun i => (v i).elim 0 y) (v107705.val X r) = 0
    have hy : aeval y p = aeval (y ∘ g) q := by rw [← aeval_rename, hq]
    rw [hr, aeval_rename, hy]
    have : (fun i => (v i).elim 0 y) ∘ Fin.val = y ∘ g := funext fun k => by simp [v, k.2]
    rw [this]

theorem w408733 {w837581 : ℕ → ℕ} (w816495 : w952187 w837581) (E : List v107705) (s : List (Option (Bool × ℕ))) (b : ℕ)
    (hE : encode E ≤ b) (hs : s.length ≤ b) (ht : ∀ q ∈ s, ∀ t ∈ q, t.2 ≤ b) :
    encode ((E, s) : w348541) ≤ (b + w837581 ((b + 2) ^ 2 + 1) + 1) ^ 2 := by
  have h1 := w816495 _ s ((b + 2) ^ 2 + 1) (by nlinarith) fun q hq => w460725 q b (ht q hq)
  exact (w733823 E s).trans (Nat.pow_le_pow_left (by omega) 2)

theorem w070775 (S : w064238) {U : w348541 → List v107705} (hU : ∀ a x, w656764 a x ↔ v922859 (U a) x) {w067719 : ℕ → ℕ}
    (hGU : ∀ a b, encode a ≤ b → encode (U a) ≤ w067719 b) {w837581 : ℕ → ℕ} (w816495 : w952187 w837581)
    (V W : Type) (R : (V ⊕ W → ℂ) → Prop) (b : ℕ) (h : w027625 b R) :
    w027625 (w067719 ((b + w837581 ((b + 2) ^ 2 + 1) + 1) ^ 2)) fun y => ∃ a, R (Sum.elim y a) := by
  classical
  obtain ⟨E, v, hE, hR⟩ := h
  let kf : Option (V ⊕ W) → ℕ := fun o => if h : ∃ i, v i = o then Nat.find h else 0
  have w837111 : ∀ i, kf (v i) ≤ i := fun i => by
    have h : ∃ j, v j = v i := ⟨i, rfl⟩
    simp only [kf, h, dite_true]; exact Nat.find_min' _ rfl
  have w272424 : ∀ i, v (kf (v i)) = v i := fun i => by
    have h : ∃ j, v j = v i := ⟨i, rfl⟩
    simp only [kf, h, dite_true]; exact Nat.find_spec h
  let sf : ℕ → Option (Bool × ℕ) := fun i => match v i with
    | some (Sum.inl _) => some (false, i)
    | some (Sum.inr _) => some (true, kf (v i))
    | none => none
  obtain ⟨s, hs⟩ : ∃ s, s = List.ofFn fun i : Fin (encode E) => sf i := ⟨_, rfl⟩
  let v' : ℕ → Option V := fun i => match v i with
    | some (Sum.inl a) => some a
    | _ => none
  refine ⟨U (E, s), v', hGU _ _ (w408733 w816495 E s b hE (by rw [hs, List.length_ofFn]; exact hE) ?_), fun y => ?_⟩
  · intro q hq t ht
    rw [hs] at hq
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hq
    have hi : (i : ℕ) < b := lt_of_lt_of_le i.2 hE
    simp only [sf] at ht
    split at ht
    · simp at ht; rw [← ht]; exact hi.le
    · simp at ht; rw [← ht]; exact (w837111 i).trans hi.le
    · simp at ht
  ·
    have pt : ∀ (z : ℕ → ℂ) (a : W → ℂ), (∀ i w, v i = some (Sum.inr w) → z (kf (v i)) = a w) →
        ∀ i < encode E, w116058 s (fun i => (v' i).elim 0 y) z i = (v i).elim 0 (Sum.elim y a) := by
      intro z a hza i hi
      have hsi : s.getD i none = sf i := by rw [hs, w526019 _ _ hi]
      unfold w116058
      rw [hsi]
      rcases w731994 : v i with _ | a' | w
      · simp [sf, w731994]
      · simp [sf, v', w731994]
      · simp only [sf, w731994, Option.elim, Bool.cond_true, Sum.elim_inr]
        rw [← w731994]
        exact hza i w w731994
    rw [← hU]
    unfold w656764
    simp only [hR]
    constructor
    · rintro ⟨a, ha⟩
      let z : ℕ → ℂ := fun k => match v k with
        | some (Sum.inr w) => a w
        | _ => 0
      refine ⟨z, (w752718 S (pt z a fun i w hw => ?_)).2 ha⟩
      have hk := w272424 i
      rw [hw] at hk
      simp only [z, hw, hk]
    · rintro ⟨z, hz⟩
      exact ⟨fun w => z (kf (some (Sum.inr w))), (w752718 S (pt z _ fun i w hw => by rw [hw])).1 hz⟩

theorem w024504 (S : w064238) {U : w348541 → List v107705} (hU : ∀ a x, w656764 a x ↔ v922859 (U a) x) {w067719 : ℕ → ℕ}
    (hGU : ∀ a b, encode a ≤ b → encode (U a) ≤ w067719 b) {w837581 : ℕ → ℕ} (w816495 : w952187 w837581)
    (V : Type) (R : (V → ℂ) → Prop) (e : V → ℕ) (b : ℕ) (h : w027625 b R) (he : ∀ v, e v ≤ b) :
    ∃ E : List v107705, encode E ≤ w067719 ((b + w837581 ((b + 2) ^ 2 + 1) + 1) ^ 2) ∧
      ∀ x : ℕ → ℂ, R (x ∘ e) ↔ v922859 E x := by
  obtain ⟨E, v, hE, hR⟩ := h
  obtain ⟨s, hs⟩ : ∃ s, s = List.ofFn fun i : Fin (encode E) => (v i).map fun a => (false, e a) := ⟨_, rfl⟩
  refine ⟨U (E, s), hGU _ _ (w408733 w816495 E s b hE (by rw [hs, List.length_ofFn]; exact hE) ?_), fun x => ?_⟩
  · intro q hq t ht
    rw [hs] at hq
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hq
    obtain ⟨a, -, rfl⟩ := Option.mem_map.1 ht
    exact he a
  · have pt : ∀ z : ℕ → ℂ, ∀ i < encode E, w116058 s x z i = (v i).elim 0 (x ∘ e) := by
      intro z i hi
      unfold w116058
      rw [hs, w526019 _ _ hi]
      cases v i <;> simp
    rw [← hU, hR]
    unfold w656764
    exact ⟨fun h => ⟨fun _ => 0, (w752718 S (pt _)).2 h⟩, fun ⟨z, hz⟩ => (w752718 S (pt z)).1 hz⟩

end w132453
end w439130.w618655
