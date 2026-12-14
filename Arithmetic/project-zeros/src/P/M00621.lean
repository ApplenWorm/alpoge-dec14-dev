module
public import P.M08549
public import P.M31066
public import P.M29121
public import P.M08247

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace w883580.Field
open w357961 w357961.w080701

namespace w215969

theorem w959733 (s m m' : ℕ) [NeZero s] [NeZero m] (hm : s * m = m') (x : ℕ) (y : ZMod m) :
    ((((x : ℤ) + (s : ℤ) * (y.val : ℤ)) : ℤ) : ZMod m') =
      ((((x : ZMod s)).val + s * (y + ((x / s : ℕ) : ZMod m)).val : ℕ) : ZMod m') := by
  have e : y + ((x / s : ℕ) : ZMod m) = ((y.val + x / s : ℕ) : ZMod m) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [ZMod.val_natCast, e, ZMod.val_natCast, ← w748015 s m m' x y.val hm]
  push_cast
  ring

end w215969

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

namespace w865716
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : w865716 b c)

theorem w064210 : ∀ d k, G.n - k = d → k ≤ G.n → w369767 (fun ω => w909024 b (G.M k) (G.w641148 k ω)) := by
  intro d
  induction d with
  | zero =>
    intro k hd hk
    have hk' : k = G.n := by omega
    subst hk'
    have hM : G.B₀ = G.M G.n := (w603657.w357652 G).symm
    have h := w063112.w523873 (w603657.w083633 G)
      (Equiv.piCongrRight fun _ : D => (ZMod.ringEquivCongr hM).toEquiv)
    convert h using 1
    funext ω
    funext j
    apply ZMod.val_injective
    rw [w603657.w975867 G ω, w603657.w049767, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by rw [← hM]; exact ZMod.val_lt _)]
    simp only [Equiv.piCongrRight_apply, Pi.map_apply]
    exact (ZMod.ringEquivCongr_val hM (G.Z ω j)).symm
  | succ d ih =>
    intro k hd hk
    have w999132 : k < G.n := by omega
    have : NeZero G.s := ⟨(w603657.w540476 G).ne'⟩
    have hY := ih (k + 1) (by omega) (by omega)
    have hMk : G.s * G.M (k + 1) = G.M k := (w603657.w660966 G w999132).symm
    have w800729 := Indep.w381272 hY (w603657.w439905 G w999132).symm
      (fun x : w778835 D (G.w990750 k) => Equiv.addRight (fun j => (((x j).val / G.s : ℕ) : ZMod (G.M (k + 1)))))
    have hs := w603657.w011089 G k
    have hA : w369767 (fun ω => fun j => (((G.X k ω j).val : ℕ) : ZMod G.s)) := by
      have hf : Function.Surjective ((ZMod.castHom hs (ZMod G.s)).toAddMonoidHom.compLeft D) := by
        intro y
        choose f hf using fun j => ZMod.ringHom_surjective (ZMod.castHom hs (ZMod G.s)) (y j)
        exact ⟨f, funext hf⟩
      have h := w369767.comp (w603657.w790065 G w999132) (w904530 _ hf)
      convert h using 1
      funext ω
      funext j
      exact (ZMod.cast_eq_val (G.X k ω j)).symm
    have w797287 := w800729.2.symm.mono
      (w063112.w733382 (G.X k) fun x : w778835 D (G.w990750 k) => fun j => (((x j).val : ℕ) : ZMod G.s))
      (w063112.w656511 _)
    have hP := w250976.2 ⟨hA, w800729.1, w797287⟩
    have hR := w063112.w523873 hP (w215969.w242101 (D := D) G.s (G.M (k + 1)) (G.M k) hMk)
    convert hR using 1
    funext ω
    funext j
    rw [w215969.w832339, w603657.w688566 G w999132 ω, w147857 b,
      show ∀ t, w909024 b (G.M k) t j = ((b.repr t j : ℤ) : ZMod (G.M k)) from fun _ => rfl,
      map_add, Finsupp.add_apply, w577046 b, w603657.w017388,
      w603657.w952688 G (by omega : k + 1 ≤ G.n)]
    exact w215969.w959733 G.s (G.M (k + 1)) (G.M k) hMk _ _

theorem w792467 {k : ℕ} (hk : k ≤ G.n) : w369767 (fun ω => w909024 b (G.M k) (G.w641148 k ω)) :=
  G.w064210 _ k rfl hk

theorem w058114 {k : ℕ} (hk : k ≤ G.n) : (fun ω => w136914 b (w909024 b (G.M k) (G.w641148 k ω))) = G.w641148 k := by
  funext ω
  exact w603657.w762918 G hk ω

theorem w148365 {k : ℕ} (hk : k ≤ G.n) :
    w704569 (G.w641148 k) (fun ω => ((fun j : {j : Fin G.n // k ≤ (j : ℕ)} => G.X j ω), G.Z ω)) :=
  w603657.w148365 G hk

theorem w622658 {k : ℕ} (hk : k < G.n) :
    v780494 (fun ω => G.w641148 k ω ≠ w136914 b (G.X k ω) + (G.s : 𝓞 L) * G.w641148 (k + 1) ω) ≤ (Fintype.card D : ℝ) / G.u := by
  have : NeZero G.s := ⟨(w603657.w540476 G).ne'⟩
  have hY := G.w792467 (k := k + 1) (by omega)
  have hind : Indep (fun ω => w909024 b (G.M (k + 1)) (G.w641148 (k + 1) ω))
      (fun ω => (b.equivFun.symm (fun j => (((G.X k ω j).val / G.s : ℕ) : ℤ)))) :=
    (w603657.w439905 G hk).symm.mono (w063112.w656511 _)
      (w063112.w733382 (G.X k) fun x : w778835 D (G.w990750 k) =>
        b.equivFun.symm (fun j => (((x j).val / G.s : ℕ) : ℤ)))
  have hB : ∀ ω, w154501 b (b.equivFun.symm (fun j => (((G.X k ω j).val / G.s : ℕ) : ℤ))) ≤ G.M (k + 1) / G.u := by
    intro ω
    simp only [w154501]
    refine Finset.sup_le fun j _ => ?_
    rw [w603657.w162194, Int.natAbs_natCast]
    have hx : (G.X k ω j).val < G.M (k + 1) * G.u :=
      (ZMod.val_lt (G.X k ω j)).trans_eq (by show G.w990750 k = _; rw [w603657.w047239 G k, mul_comm])
    rw [w603657.w934726 G, ← Nat.div_div_eq_div_mul]
    exact Nat.div_le_div_right ((Nat.div_lt_iff_lt_mul (w603657.w199467 G)).2 hx).le
  have h := w155340 b hY hind hB
  have hu : (0 : ℝ) < G.u := by exact_mod_cast w603657.w199467 G
  have w646646 : (0 : ℝ) < G.M (k + 1) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hc : ((G.M (k + 1) / G.u : ℕ) : ℝ) = (G.M (k + 1) : ℝ) / G.u :=
    Nat.cast_div (w603657.w807297 G _) hu.ne'
  refine (w063112.w262259 fun ω => ?_).trans_le (h.trans (le_of_eq ?_))
  swap
  · rw [hc, mul_div_assoc, div_right_comm, div_self w646646.ne', mul_one_div]
  rw [ne_eq, ne_eq, b.ext_elem_iff, b.ext_elem_iff]
  refine not_congr (forall_congr' fun j => ?_)
  clear h hind hB hY hc
  have hMk : G.M k = G.s * G.M (k + 1) := w603657.w660966 G hk
  have hW : b.repr (w136914 b (G.X k ω) + (G.s : 𝓞 L) * G.w641148 (k + 1) ω) j =
      (((G.X k ω j).val + G.s * (w909024 b (G.M (k + 1)) (G.w641148 (k + 1) ω) j).val : ℕ) : ℤ) := by
    rw [map_add, Finsupp.add_apply, w577046 b, w603657.w017388,
      w603657.w952688 G (by omega : k + 1 ≤ G.n)]
    push_cast
    ring
  have h1 : b.repr (G.w641148 k ω) j = ((((G.X k ω j).val + G.s * (w909024 b (G.M (k + 1)) (G.w641148 (k + 1) ω) j).val) % G.M k : ℕ) : ℤ) := by
    rw [w603657.w688566 G hk ω, w577046 b,
      show ∀ t, w909024 b (G.M k) t j = ((b.repr t j : ℤ) : ZMod (G.M k)) from fun _ => rfl, hW,
      Int.cast_natCast, ZMod.val_natCast]
  have e2 : w251105 b (w909024 b (G.M (k + 1)) (G.w641148 (k + 1) ω)) (b.equivFun.symm (fun j => (((G.X k ω j).val / G.s : ℕ) : ℤ))) j =
      (((w909024 b (G.M (k + 1)) (G.w641148 (k + 1) ω) j).val + (G.X k ω j).val / G.s : ℕ) : ZMod (G.M (k + 1))) := by
    show (w909024 b (G.M (k + 1)) (G.w641148 (k + 1) ω) j) + ((b.repr (b.equivFun.symm (fun j => (((G.X k ω j).val / G.s : ℕ) : ℤ))) j : ℤ) : ZMod (G.M (k + 1))) = _
    rw [w603657.w162194, Int.cast_natCast, Nat.cast_add, ZMod.natCast_zmod_val]
  have h2 : b.repr (w136914 b (w251105 b (w909024 b (G.M (k + 1)) (G.w641148 (k + 1) ω)) (b.equivFun.symm (fun j => (((G.X k ω j).val / G.s : ℕ) : ℤ))))) j =
      ((((w909024 b (G.M (k + 1)) (G.w641148 (k + 1) ω) j).val + (G.X k ω j).val / G.s) % G.M (k + 1) : ℕ) : ℤ) := by
    rw [w577046 b, e2, ZMod.val_natCast]
  have h3 : b.repr (w136914 b (w909024 b (G.M (k + 1)) (G.w641148 (k + 1) ω)) + (b.equivFun.symm (fun j => (((G.X k ω j).val / G.s : ℕ) : ℤ)))) j =
      (((w909024 b (G.M (k + 1)) (G.w641148 (k + 1) ω) j).val + (G.X k ω j).val / G.s : ℕ) : ℤ) := by
    rw [map_add, Finsupp.add_apply, w577046 b, w603657.w162194]
    push_cast
    ring
  rw [h1, hW, h2, h3, Nat.cast_inj, Nat.cast_inj, ← not_iff_not, ← ne_eq, ← ne_eq,
    w215969.w271469 _ _ (Nat.pos_of_ne_zero (NeZero.ne _)),
    w215969.w271469 _ _ (Nat.pos_of_ne_zero (NeZero.ne _)), hMk]
  exact w215969.w222461 _ _ _ _ (w603657.w540476 G)

theorem w125368 {c₀ : ℤ} (hc : c₀ = 0 ∨ c₀ = 1) {k : ℕ} (hk : k < G.n) :
    w369767 (fun ω => w909024 b (G.w990750 k) (G.small (G.w603930 c₀) k ω)) := by
  have h := (Indep.w381272 (w603657.w790065 G hk) (w603657.w415534 G c₀ hk)
    fun y : 𝓞 L => Equiv.addRight (w909024 b (G.w990750 k) (G.π k * y))).1
  convert h using 1
  funext ω
  rw [w603657.v707503 G _ hk ω, w147857 b, w575385 b, w147857 b]
  rfl

theorem w554645 {c₀ : ℤ} (hc : c₀ = 0 ∨ c₀ = 1) {k : ℕ} (hk : k < G.n) :
    (fun ω => w136914 b (w909024 b (G.w990750 k) (G.small (G.w603930 c₀) k ω))) = G.small (G.w603930 c₀) k := by
  funext ω
  rw [w603657.v707503 G _ hk ω, w147857 b]

theorem w162941 (c₀ : ℤ) {k : ℕ} (hk : k ≤ G.n) :
    w704569 (G.small (G.w603930 c₀) k) (fun ω => ((fun j : {j : Fin G.n // k ≤ (j : ℕ)} => G.X j ω), G.R ω)) :=
  w603657.w162941 G c₀ hk

theorem w518655 {c₀ : ℤ} (hc : c₀ = 0 ∨ c₀ = 1) {k : ℕ} (hk : k < G.n) :
    v780494 (fun ω => G.small (G.w603930 c₀) k ω ≠ w136914 b (G.X k ω) + G.π k * G.small (G.w603930 c₀) (k + 1) ω) ≤
      1 / (G.u : ℝ) := by
  have hind : Indep (G.X k) (fun ω => G.π k * G.small (G.w603930 c₀) (k + 1) ω) :=
    (w603657.w415534 G c₀ hk).mono (w063112.w656511 _)
      (w063112.w733382 (G.small (G.w603930 c₀) (k + 1)) fun y => G.π k * y)
  have hu : (0 : ℝ) < G.u := by exact_mod_cast w603657.w199467 G
  have hc1 : 1 ≤ c := G.law.one_le
  have hH := G.w992280
  obtain ⟨side, w910240, w466872⟩ : ∃ side : ℕ, (∀ ω, w154501 b (G.small (G.w603930 c₀) (k + 1) ω) ≤ side) ∧
      c ^ 4 * G.w212115 * side * G.u ≤ G.w990750 k := by
    rcases Nat.lt_or_ge (k + 1) G.n with hlt | w112245
    · refine ⟨G.w990750 (k + 1), fun ω => ?_, ?_⟩
      · rw [w603657.v707503 G _ hlt ω]
        exact (w861661 b _).le
      · have e : (G.w990750 k : ℝ) = (G.u : ℝ) * ((G.w990750 (k + 1) : ℝ) * (G.u : ℝ)) := by
          rw [w603657.w533694 G hlt, w603657.w934726 G]
          push_cast
          ring
        rw [e]
        have h0 : (0 : ℝ) ≤ (G.w990750 (k + 1) : ℝ) * (G.u : ℝ) := by positivity
        calc c ^ 4 * G.w212115 * (G.w990750 (k + 1) : ℝ) * G.u = c ^ 4 * G.w212115 * ((G.w990750 (k + 1) : ℝ) * (G.u : ℝ)) := by ring
          _ ≤ (G.u : ℝ) * ((G.w990750 (k + 1) : ℝ) * (G.u : ℝ)) := mul_le_mul_of_nonneg_right G.le_u h0
    · have w999132 : k + 1 = G.n := by omega
      refine ⟨G.w005243, fun ω => ?_, ?_⟩
      · rw [w999132, w603657.w222780    G]
        rcases hc with rfl | rfl
        · simp [w865716.w603930, w154501]
        · simp only [w865716.w603930, Int.cast_one, one_mul]
          exact (w861661 b _).le
      · have e : (G.w990750 k : ℝ) = (G.B₀ : ℝ) * (G.u : ℝ) := by
          rw [w603657.w412804 G         w999132]
          push_cast
          ring
        rw [e]
        exact mul_le_mul_of_nonneg_right G.w761746 hu.le
  have hB : ∀ ω, w154501 b (G.π k * G.small (G.w603930 c₀) (k + 1) ω) ≤ ⌊c ^ 3 * G.w212115 * side⌋₊ := by
    intro ω
    apply Nat.le_floor
    calc (w154501 b (G.π k * G.small (G.w603930 c₀) (k + 1) ω) : ℝ)
        ≤ c ^ 3 * NumberField.house (G.π k : L) * w154501 b (G.small (G.w603930 c₀) (k + 1) ω) :=
          G.law.w387984 _ _
      _ ≤ c ^ 3 * G.w212115 * side := by
          have h1 : (w154501 b (G.small (G.w603930 c₀) (k + 1) ω) : ℝ) ≤ side := by exact_mod_cast w910240 ω
          have h2 := G.w671160 k
          have h3 : 0 ≤ NumberField.house (G.π k : L) := NumberField.house_nonneg _
          gcongr
  have h := w155340 b (w603657.w790065 G hk) hind hB
  refine (w063112.w262259 fun ω => ?_).trans_le (h.trans ?_)
  · rw [w603657.v707503 G _ hk ω, w575385 b, w147857 b]
    rfl
  · have hN : (0 : ℝ) < G.w990750 k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hfl : (⌊c ^ 3 * G.w212115 * side⌋₊ : ℝ) ≤ c ^ 3 * G.w212115 * side := Nat.floor_le (by positivity)
    have hcard : (Fintype.card D : ℝ)      ≤ c := G.law.card_le
    rw [div_le_div_iff₀ hN hu]
    calc (Fintype.card D : ℝ) * (⌊c ^      3 * G.w212115 * side⌋₊ : ℝ) * G.u ≤ c * (c ^ 3 * G.w212115 * side) * G.u := by
          apply mul_le_mul_of_nonneg_right _ hu.le
          exact mul_le_mul hcard hfl (by   positivity) (by linarith)
      _ = c ^ 4 * G.w212115 * side * G.u := by ring
      _ ≤ G.w990750 k := w466872
      _ = 1 * G.w990750 k := by ring

end w865716
end w883580.Field
