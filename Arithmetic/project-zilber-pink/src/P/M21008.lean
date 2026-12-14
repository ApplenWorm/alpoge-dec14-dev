module
public import P.M42020
public import P.M82388
public import P.M00246
public import P.M01635
public import P.M41073
public import P.M01095

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

namespace w003011
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L)

theorem w584570 {sc' : w816080} {ν : Type} {w340002 : ν → ℕ} [∀ γ, NeZero (w340002 γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (w381627 : Finset (ν × (L ≃ₐ[ℚ] L)))
    (J : ∀ i : w381627, w.w514595 sc' i.1.2 (w340002 i.1.1) (a i.1)) {γ : ν} (hγ : ∀ τ', (γ, τ') ∉ w381627) :
    w.w897876 w381627 J γ = 0 := by
  funext X
  rw [Pi.zero_apply]
  unfold w178017.w897876
  simp only [hγ, dif_neg, not_false_eq_true]
  exact w883580.w375732 _

def w187865 {sc : w816080} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {b b' : ℕ → ℝ → ℝ≥0} (h : b = b')
    (J : w.w514595 sc β q b) : w.w514595 sc β q b' :=
  h ▸ J

theorem w821593 {sc : w816080} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {b b' : ℕ → ℝ → ℝ≥0} (h : b = b')
    (J : w.w514595 sc β q b) : (w187865 w h J).Y = J.Y := by
  subst h
  rfl

end w003011

namespace w178017
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L)

theorem w889322.w180599 {sc sc' : w816080} {ν : Type} [Fintype ν] [DecidableEq ν] {w340002 : ν → ℕ} [∀ γ, NeZero (w340002 γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (w381627 : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ w381627, a i = 0)
    (J : ∀ i : w381627, w.w514595 sc' i.1.2 (w340002 i.1.1) (a i.1)) (hω : w.w231743 sc.ω) (hc : w.w809109 ≤ sc'.T)
    (w860269 : sc'.ω = sc.ω) (hn : sc'.n = sc.n) (hτ : sc'.τ = sc.τ) (hY : sc'.Y = sc.Y) (hT : sc.T ≤ sc'.T)
    (hs : ∀ i, w849085 sc.n (a i)) (hε : w381627.card * sc'.e + sc.e / 2 ≤ 1 / 10)
    (he : 3600 * w381627.card * sc'.e ≤ sc.e) (w415612 : Real.log (sc'.G / sc'.e) ≤ sc.T)
    (hN : (w381627.card : ℝ) ≤ Real.exp sc.T) (hG : (50 * w.w809109 * (w381627.card : ℝ) ^ 2 * sc.T) ^ 2 * sc'.G ≤ sc.G) {o : ℝ} (w122121 : o ≤ 1)
    (ho : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc'.e * sc'.T ^ 2 ≤ o) :
    ∃ Λ : w.w889322 sc ν w340002 a o, (∀ γ X, Λ.part γ X = w.w897876 w381627 J γ X) ∧
      ∀ γ, (∀ τ', (γ, τ') ∉ w381627) → Λ.part γ = 0 := by
  classical
  have hfm : ∀ γ, w085601 sc a γ = w085601 sc' a γ := fun γ => by simp only [w085601, hn]
  have hfg : ∀ γ, w725294 sc a γ = w725294 sc' a γ := fun γ => by simp only [w725294, hn]
  have w404670 : 0 ≤ sc.T := by have := sc.w487912; linarith
  refine ⟨{ part := fun γ => w.w897876 w381627 J γ
            eqv := fun γ => ?_
            w252960 := fun γ X hX => w003011.w596481 w w381627 ha0 J hc ho γ hX
            fix := fun γ X hX => ?_
            w973593 := fun X hX => w.w317285 hω w381627 ha0 hs J w860269 hn hτ hY hε he w415612 hN hG X hX
            w666091 := fun γ X hX => by rw [hfm]; exact w003011.w873738 w w381627 ha0 J hc ho γ hX
            neg_le := fun γ X hX B hB => by
              rw [hfm]
              exact w003011.w617281 w w381627 ha0 J hc ho γ hX B
                (hB.trans (pow_le_pow_left₀ w404670 hT 2))
            gram := fun γ X hX => by rw [hfg]; exact w003011.w630306 w w381627 ha0 J hc ho γ hX
            w803044 := fun γ X hX => by
              rw [← hn, ← hY]
              exact w003011.w278294 w w381627 ha0 J hc ho γ hX w122121 }, fun γ X => rfl,
    fun γ hγ => w003011.w584570 w w381627 J hγ⟩
  · intro g E hE
    unfold w178017.w897876
    rw [w093033]
    congr 1
    funext τ'
    split_ifs with h
    · exact (J ⟨(γ, τ'), h⟩).eqv g E hE
    · exact w834850 g
  · intro g hg
    unfold w178017.w897876
    rw [w093033]
    congr 1
    funext τ'
    split_ifs with h
    · exact (J ⟨(γ, τ'), h⟩).fix X hX g hg
    · exact w834850 g

open Classical in
def w140335 {κ ν : Type} (pos : κ → ν) (σ : L ≃ₐ[ℚ] L) (w032288 : κ → ℕ → ℝ → ℝ≥0) :
    ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 :=
  fun i => if i.2 = σ then Function.extend pos w032288 0 i.1 else 0

end w178017

namespace w003011
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L)

open Classical in
def w910981 {κ ν : Type} [Fintype κ] (pos : κ → ν) (σ : L ≃ₐ[ℚ] L) : Finset (ν × (L ≃ₐ[ℚ] L)) :=
  Finset.univ.image fun α => (pos α, σ)

theorem w683046 {κ ν : Type} [Fintype κ] (pos : κ → ν) (σ : L ≃ₐ[ℚ] L) (i : ν × (L ≃ₐ[ℚ] L)) :
    i ∈ w910981 pos σ ↔ ∃ α, (pos α, σ) = i := by
  classical
  unfold w910981
  simp only [Finset.mem_image, Finset.mem_univ, true_and]

theorem w535136 {κ ν : Type} [Fintype κ] {pos : κ → ν} (hpos : Function.Injective pos)
    (σ : L ≃ₐ[ℚ] L) : (w910981 pos σ).card = Fintype.card κ := by
  classical
  unfold w910981
  rw [Finset.card_image_of_injective _ fun α α' h => hpos (congrArg Prod.fst h), Finset.card_univ]

theorem w766042 {κ ν : Type} {pos : κ → ν} (hpos : Function.Injective pos) (σ : L ≃ₐ[ℚ] L)
    (w032288 : κ → ℕ → ℝ → ℝ≥0) (α : κ) : w178017.w140335 pos σ w032288 (pos α, σ) = w032288 α := by
  unfold w178017.w140335
  rw [if_pos rfl]
  exact hpos.extend_apply w032288 0 α

theorem w257841 {κ ν : Type} [Fintype κ] (pos : κ → ν) (σ : L ≃ₐ[ℚ] L) (w032288 : κ → ℕ → ℝ → ℝ≥0) :
    ∀ i ∉ w910981 pos σ, w178017.w140335 pos σ w032288 i = 0 := by
  intro i hi
  unfold w178017.w140335
  split_ifs with h
  · rw [Function.extend_apply' _ _ _ ?_]
    · rfl
    rintro ⟨α, hα⟩
    exact hi ((w683046 pos σ i).2 ⟨α, Prod.ext hα h.symm⟩)
  · rfl

def w061252 {w688360 : w816080} {σ : L ≃ₐ[ℚ] L} {κ : Type} {w032288 : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ}
    (U : w.w613840 w688360 σ κ w032288 β c) {ν : Type} {w340002 : ν → ℕ} [∀ γ, NeZero (w340002 γ)] {pos : κ → ν}
    (hpos : Function.Injective pos) (hN : U.w668408 fun α => w340002 (pos α)) (α : κ) (p : ν × (L ≃ₐ[ℚ] L))
    (hp : (pos α, σ) = p) : w.w514595 w688360 p.2 (w340002 p.1) (w178017.w140335 pos σ w032288 p) := by
  subst hp
  exact w187865 w (w766042 hpos σ w032288 α).symm (U.w277285 α (w340002 (pos α)) (hN α).2.1 (hN α).2.2)

def w437144 {w688360 : w816080} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] {w032288 : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ}
    (U : w.w613840 w688360 σ κ w032288 β c) {ν : Type} {w340002 : ν → ℕ} [∀ γ, NeZero (w340002 γ)] {pos : κ → ν}
    (hpos : Function.Injective pos) (hN : U.w668408 fun α => w340002 (pos α)) :
    ∀ i : w910981 pos σ, w.w514595 w688360 i.1.2 (w340002 i.1.1) (w178017.w140335 pos σ w032288 i.1) := fun i =>
  w061252 w U hpos hN ((w683046 pos σ i.1).1 i.2).choose i.1 ((w683046 pos σ i.1).1 i.2).choose_spec

theorem w951354 {w688360 : w816080} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] {w032288 : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ}
    (U : w.w613840 w688360 σ κ w032288 β c) {ν : Type} {w340002 : ν → ℕ} [∀ γ, NeZero (w340002 γ)] {pos : κ → ν}
    (hpos : Function.Injective pos) (hN : U.w668408 fun α => w340002 (pos α)) (α : κ) (h : (pos α, σ) ∈ w910981 pos σ) :
    (w437144 w U hpos hN ⟨(pos α, σ), h⟩).Y = (U.w277285 α (w340002 (pos α)) (hN α).2.1 (hN α).2.2).Y := by
  have key : ∀ (α' : κ) (hp : (pos α', σ) = (pos α, σ)),
      (w061252 w U hpos hN α' (pos α, σ) hp).Y = (U.w277285 α (w340002 (pos α)) (hN α).2.1 (hN α).2.2).Y := by
    intro α' hp
    obtain rfl : α' = α := hpos (congrArg Prod.fst hp)
    exact w821593 w _ _
  exact key _ _

end w003011

namespace w178017
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L)

theorem w613840.w002935 {sc w688360 : w816080} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] [DecidableEq κ]
    {w032288 : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ} (U : w.w613840 w688360 σ κ w032288 β c) {ν : Type} [Fintype ν] [DecidableEq ν]
    {w340002 : ν → ℕ} [∀ γ, NeZero (w340002 γ)] (pos : κ → ν) (hpos : Function.Injective pos)
    (hN : U.w668408 fun α => w340002 (pos α)) (hω : w.w231743 sc.ω) (hc : w.w809109 ≤ w688360.T)
    (w860269 : w688360.ω = sc.ω) (hn : w688360.n = sc.n) (hτ : w688360.τ = sc.τ) (hY : w688360.Y = sc.Y) (hT : sc.T ≤ w688360.T)
    (hs : ∀ α, w849085 sc.n (w032288 α)) (hε : Fintype.card κ * w688360.e + sc.e / 2 ≤ 1 / 10)
    (he : 3600 * Fintype.card κ * w688360.e ≤ sc.e) (w415612 : Real.log (w688360.G / w688360.e) ≤ sc.T)
    (w690640 : (Fintype.card κ : ℝ) ≤ Real.exp sc.T)
    (hG : (50 * w.w809109 * (Fintype.card κ : ℝ) ^ 2 * sc.T) ^ 2 * w688360.G ≤ sc.G) {o : ℝ} (w122121 : o ≤ 1)
    (ho : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * w688360.e * w688360.T ^ 2 ≤ o) :
    ∃ Λ : w.w889322 sc ν w340002 (w140335 pos σ w032288) o,
      (∀ X : ∀ γ, w131897 → w778835 w.D (w340002 γ), w369767 (fun t α => X (pos α) t) →
        Λ.v749107 X = U.w978769 (fun α => w340002 (pos α)) hN fun α => X (pos α)) ∧
      ∀ γ, γ ∉ Set.range pos → Λ.part γ = 0 := by
  classical
  have hcard := w003011.w535136 (L := L) hpos σ
  have hs' : ∀ i, w849085 sc.n (w140335 pos σ w032288 i) := by
    intro i
    by_cases hi : i ∈ w003011.w910981 pos σ
    · obtain ⟨α, rfl⟩ := (w003011.w683046 pos σ i).1 hi
      rw [w003011.w766042 hpos σ w032288 α]
      exact hs α
    · rw [w003011.w257841 pos σ w032288 i hi]
      exact ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  have w272302 : ∀ γ, γ ∉ Set.range pos → ∀ τ', (γ, τ') ∉ w003011.w910981 pos σ := by
    intro γ hγ τ' hm
    obtain ⟨α, hα⟩ := (w003011.w683046 pos σ _).1 hm
    exact hγ ⟨α, congrArg Prod.fst hα⟩
  obtain ⟨Λ, w998640, w579418⟩ := w889322.w180599 w (w003011.w910981 pos σ) (w003011.w257841 pos σ w032288)
    (w003011.w437144 w U hpos hN) hω hc w860269 hn hτ hY hT hs' (by rw [hcard]; exact hε)
    (by rw [hcard]; exact he) w415612 (by rw [hcard]; exact w690640) (by rw [hcard]; exact hG) w122121 ho
  refine ⟨Λ, fun X hX => ?_, fun γ hγ => w579418 γ (w272302 γ hγ)⟩
  set y : κ → w.W.M.F := fun α => (U.w277285 α (w340002 (pos α)) (hN α).2.1 (hN α).2.2).Y (X (pos α)) with hy
  haveI : w.W.IsDense := Ext.w175832 w.tov166225.toExt
  have w815779 := (w834876 (E := fun α => X (pos α))).1 hX
  obtain ⟨𝒦, w209780, hmem, -⟩ := w525773 w815779.2 (x := y) fun α =>
    ⟨(U.w277285 α (w340002 (pos α)) (hN α).2.1 (hN α).2.2).w252960 _ (w815779.1 α),
      (U.w277285 α (w340002 (pos α)) (hN α).2.1 (hN α).2.2).fix _ (w815779.1 α)⟩
  set f : ν → w.W.M.F := fun γ => w.w897876 (w003011.w910981 pos σ) (w003011.w437144 w U hpos hN) γ (X γ)
    with hf
  have w617967 : ∀ α, f (pos α) = y α := by
    intro α
    have w833458 : ∀ τ', ((pos α, τ') ∈ w003011.w910981 pos σ ↔ τ' = σ) := by
      intro τ'
      rw [w003011.w683046]
      constructor
      · rintro ⟨α', h'⟩
        exact (congrArg Prod.snd h').symm
      · rintro rfl
        exact ⟨α, rfl⟩
    show w381257 Finset.univ _ = y α
    refine (congrArg (w381257 Finset.univ) (funext fun τ' => ?_)).trans (?_ : w381257 Finset.univ
      (fun τ' : L ≃ₐ[ℚ] L => if τ' = σ then y α else 0) = y α)
    · by_cases h : τ' = σ
      · subst h
        rw [dif_pos ((w833458 _).2 rfl), if_pos rfl, w003011.w951354]
      · rw [dif_neg (fun h' => h ((w833458 _).1 h')), if_neg h]
    have hK : ∀ τ' : L ≃ₐ[ℚ] L, (if τ' = σ then y α else 0) ∈ 𝒦 := by
      intro τ'
      split_ifs
      · exact hmem α
      · exact w209780.zero
    rw [w883580.w235427 w209780 _ hK _ Finset.univ {σ} rfl (Finset.subset_univ _)
      (fun i _ hi => if_neg (by simpa using hi))]
    simp [w381257]
  have hfK : ∀ γ, f γ ∈ 𝒦 := by
    intro γ
    by_cases hγ : γ ∈ Set.range pos
    · obtain ⟨α, rfl⟩ := hγ
      rw [w617967]
      exact hmem α
    · rw [hf]
      simp only
      rw [w003011.w584570 w _ _ (w272302 γ hγ)]
      exact w209780.zero
  have w167635 : Λ.v749107 X = w381257 Finset.univ f := by
    unfold w889322.v749107
    simp only [w998640, hf]
  rw [w167635, w883580.w235427 w209780 f hfK _ Finset.univ (Finset.univ.image pos) rfl (Finset.subset_univ _)
    (fun γ _ hγ => ?_), ← w883580.w870219 w209780 f hfK pos Finset.univ (fun i _ j _ h => hpos h)]
  · unfold w613840.w978769
    exact congrArg _ (funext w617967)
  · rw [hf]
    simp only
    have hr : γ ∉ Set.range pos := by
      rintro ⟨α, rfl⟩
      exact hγ (Finset.mem_image_of_mem _ (Finset.mem_univ α))
    rw [w003011.w584570 w _ _ (w272302 γ hr)]
    rfl

variable {w} in
def w613840.w767388 {w688360 : w816080} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] [DecidableEq κ] {w032288 : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ}
    (U : w.w613840 w688360 σ κ w032288 β c) (sc : w816080) (o : ℝ) : Prop :=
  ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (w340002 : ν → ℕ) [∀ γ, NeZero (w340002 γ)] (pos : κ → ν),
    Function.Injective pos → ∀ hN : U.w668408 fun α => w340002 (pos α),
    ∃ Λ : w.w889322 sc ν w340002 (w140335 pos σ w032288) o,
      (∀ X : ∀ γ, w131897 → w778835 w.D (w340002 γ), w369767 (fun t α => X (pos α) t) →
        Λ.v749107 X = U.w978769 (fun α => w340002 (pos α)) hN fun α => X (pos α)) ∧
      ∀ γ, γ ∉ Set.range pos → Λ.part γ = 0

theorem w613840.v392561 {sc w688360 : w816080} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] [DecidableEq κ]
    {w032288 : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ} (U : w.w613840 w688360 σ κ w032288 β c) (hω : w.w231743 sc.ω) (hc : w.w809109 ≤ w688360.T)
    (w860269 : w688360.ω = sc.ω) (hn : w688360.n = sc.n) (hτ : w688360.τ = sc.τ) (hY : w688360.Y = sc.Y) (hT : sc.T ≤ w688360.T)
    (hs : ∀ α, w849085 sc.n (w032288 α)) (hε : Fintype.card κ * w688360.e + sc.e / 2 ≤ 1 / 10)
    (he : 3600 * Fintype.card κ * w688360.e ≤ sc.e) (w415612 : Real.log (w688360.G / w688360.e) ≤ sc.T)
    (w690640 : (Fintype.card κ : ℝ) ≤ Real.exp sc.T)
    (hG : (50 * w.w809109 * (Fintype.card κ : ℝ) ^ 2 * sc.T) ^ 2 * w688360.G ≤ sc.G) {o : ℝ} (w122121 : o ≤ 1)
    (ho : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * w688360.e * w688360.T ^ 2 ≤ o) :
    U.w767388 sc o := by
  intro ν _ _ w340002 _ pos hpos hN
  exact w613840.w002935 w U pos hpos hN hω hc w860269 hn hτ hY hT hs hε he w415612 w690640 hG w122121 ho

end w178017

end w883580.Field.v690086
