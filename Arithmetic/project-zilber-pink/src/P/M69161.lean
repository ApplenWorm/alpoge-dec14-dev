module
public import P.M02932
public import P.M31403
public import P.M12982

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace w883580.Field
open w357961

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

variable (p : v921748 L) {u u' : ∀ (κ : Type) [Fintype κ], (h.A.pl p.1.P).T.Sub (κ × h.D)} {f : ℕ}
  (w963359 : w005550 (h.A.pl p.1.P).T h.ω p.1.P p.1.v113605 u f)

def w112163 {κ : Type} [Fintype κ] (S : h.W.M.Sub κ) : w963359.T'.Sub κ :=
  w963359.w958161 ((h.A.w199037 p.1.P (h.e κ S)) ⊓ u κ)

theorem w445813 {ε : ℕ → 𝓞 L} (hε : w265047 p.1.P ε) (hu : w581611 (h.A.pl p.1.P).T h.ω ε u)
    {κ : Type} [Fintype κ] [DecidableEq κ] (S : h.W.M.Sub κ) :
    w963359.J κ (h.w112163 p w963359 S) = h.A.w199037 p.1.P (h.e κ S) ⊓ u κ :=
  w963359.w267793 (w853742 (h.w590016 _ S) (w918381 _ _ (h.w483140 _) hε hu).2)

theorem w156476 {ε : ℕ → 𝓞 L} (hε : w265047 p.1.P ε) (hu : w581611 (h.A.pl p.1.P).T h.ω ε u)
    {κ : Type} [Fintype κ] [DecidableEq κ] (S : h.W.M.Sub κ) : h.w112163 p w963359 S ∈ w963359.T'.C κ := by
  rw [w963359.w926789, h.w445813 p w963359 hε hu S]
  refine ⟨((h.A.pl p.1.P).T.C (κ × h.D)).inf_mem (h.A.w087250 _ _).1.1 (hu κ).1, ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with φ hφ
  refine ((h.A.pl p.1.P).T.w644840 ?_).symm
  calc h.A.w199037 p.1.P (h.e κ S) ⊓ u κ ≤ u κ := inf_le_right
    _ = (h.A.pl p.1.P).T.w857491 0 (u κ) := (v556251.w033000 (T := (h.A.pl p.1.P).T) (hu κ).1).symm
    _ ≤ (h.A.pl p.1.P).T.w857491 (-φ) (u κ) := v556251.w884251 (T := (h.A.pl p.1.P).T) (by linarith) (hu κ).1

theorem w661759 (ε : ℕ → 𝓞 L) (hε : w265047 p.1.P ε) (w316566 : ∀ N : ℕ, ε N - 1 ∈ p.1.v113605 ^ N)
    (hε0 : ∀ (N : ℕ) (w946848 : Ideal (𝓞 L)), w946848.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ w946848 → w946848 ≠ p.1.v113605 →
      ε N ∈ w946848 ^ N)
    (hu : w581611 (h.A.pl p.1.P).T h.ω ε u) (hu' : w581611 (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.v113605) = (p.1.P : ℕ) ^ f) {κ : Type} [Fintype κ] (S : h.W.M.Sub κ) :
    w963359.J κ (h.w112163 p w963359 S) = h.A.w199037 p.1.P (h.e κ S) ⊓ u κ := by
  classical
  exact h.w445813 p w963359 hε hu S

theorem w221460 (ε : ℕ → 𝓞 L) (hε : w265047 p.1.P ε) (w316566 : ∀ N : ℕ, ε N - 1 ∈ p.1.v113605 ^ N)
    (hε0 : ∀ (N : ℕ) (w946848 : Ideal (𝓞 L)), w946848.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ w946848 → w946848 ≠ p.1.v113605 →
      ε N ∈ w946848 ^ N)
    (hu : w581611 (h.A.pl p.1.P).T h.ω ε u) (hu' : w581611 (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.v113605) = (p.1.P : ℕ) ^ f) {κ : Type} [Fintype κ] : Monotone (h.w112163 p w963359 (κ := κ)) := by
  classical
  intro S S' w497543
  apply (w963359.J κ).le_iff_le.1
  rw [h.w445813 p w963359 hε hu, h.w445813 p w963359 hε hu]
  exact inf_le_inf_right _ ((h.A.w199037 _).monotone (OrderHomClass.mono _ w497543))

theorem w817416 (ε : ℕ → 𝓞 L) (hε : w265047 p.1.P ε) (w316566 : ∀ N : ℕ, ε N - 1 ∈ p.1.v113605 ^ N)
    (hε0 : ∀ (N : ℕ) (w946848 : Ideal (𝓞 L)), w946848.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ w946848 → w946848 ≠ p.1.v113605 →
      ε N ∈ w946848 ^ N)
    (hu : w581611 (h.A.pl p.1.P).T h.ω ε u) (hu' : w581611 (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.v113605) = (p.1.P : ℕ) ^ f) {κ : Type} [Fintype κ] (S : h.W.M.Sub κ) :
    w963359.T'.v229830 (h.w112163 p w963359 S) ∧ w963359.T'.v857391 (h.w112163 p w963359 S) = w322504.w553964 S := by
  classical
  have hT : (h.A.pl p.1.P).T.v001542 p.1.P := h.w483140 p.1.P
  have hm := h.w156476 p w963359 hε hu S
  have w974735 : (h.A.pl p.1.P).T.v229830 (u κ) := (w918381 (h.A.pl p.1.P).T h.ω hT hε hu).1
  have hB := (h.A.w087250 p.1.P (h.e κ S)).1
  have w955620 : (h.A.pl p.1.P).T.v229830 (h.A.w199037 p.1.P (h.e κ S) ⊓ u κ) := hB.v467638 w974735
  have hY : w963359.T'.v229830 (h.w112163 p w963359 S) := by
    refine ⟨hm, ?_, fun r hr => ?_⟩
    · apply (w963359.J κ).le_iff_le.1
      rw [h.w445813 p w963359 hε hu, w963359.w036267]
      exact inf_le_right
    · apply (w963359.J κ).injective
      rw [w963359.w315386, w963359.w751805 r _ hm, w963359.w751805 r _ (v556251.w909028 (T := w963359.T') (ι := κ)), w963359.w036267,
        h.w445813 p w963359 hε hu, ← w974735.2.2 r hr, ← inf_assoc, inf_right_idem, w955620.2.2 r hr]
  refine ⟨hY, ?_⟩
  have hf : f ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hcard
    have hsub : Subsingleton (𝓞 L ⧸ p.1.v113605) := (Nat.card_eq_one_iff_unique.1 hcard).1
    have h1 : (1 : 𝓞 L) ∈ p.1.v113605 := (Ideal.Quotient.subsingleton_iff.1 hsub) ▸ Submodule.mem_top
    change (1 : 𝓞 L) ∈ RingHom.ker p.1.ι at h1
    exact one_ne_zero ((map_one p.1.ι).symm.trans (RingHom.mem_ker.1 h1))
  have hlg : 0 ≤ w322504.w553964 S := by
    have := w322504.w367611.monotone (bot_le : (⊥ : h.W.M.Sub κ) ≤ S)
    rwa [w322504.w629957] at this
  have hrel := w963359.w549798 (h.w112163 p w963359 S) (w963359.T'.w857491 1 (w963359.T'.o.pow κ))
  rw [h.w445813 p w963359 hε hu, w963359.w751805 1 _ (v556251.w909028 (T := w963359.T') (ι := κ)), w963359.w036267,
    w093222.w864928 h p w963359 ε hε w316566 hε0 hu hu' hcard S,
    ENNReal.ofReal_mul (Nat.cast_nonneg f), ENNReal.ofReal_natCast] at hrel
  have w029106 : (f : ℝ≥0∞) ≠ 0 := by exact_mod_cast hf
  have hY' := (ENNReal.mul_right_inj w029106 (ENNReal.natCast_ne_top f)).1 hrel
  show (w963359.T'.rel (h.w112163 p w963359 S) (w963359.T'.w857491 1 (w963359.T'.o.pow κ))).toReal = w322504.w553964 S
  rw [← hY', ENNReal.toReal_ofReal hlg]

theorem w254706 (ε : ℕ → 𝓞 L) (hε : w265047 p.1.P ε) (w316566 : ∀ N : ℕ, ε N - 1 ∈ p.1.v113605 ^ N)
    (hε0 : ∀ (N : ℕ) (w946848 : Ideal (𝓞 L)), w946848.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ w946848 → w946848 ≠ p.1.v113605 →
      ε N ∈ w946848 ^ N)
    (hu : w581611 (h.A.pl p.1.P).T h.ω ε u) (hu' : w581611 (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.v113605) = (p.1.P : ℕ) ^ f) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ)
    (S' : h.W.M.Sub κ') :
    h.w112163 p w963359 (S ⊓ S'.v663963 (toF t)) =
      h.w112163 p w963359 S ⊓ w963359.iso κ (((w963359.iso κ').symm (h.w112163 p w963359 S')).v663963 t) := by
  classical
  apply (w963359.J κ).injective
  rw [w963359.w315386, w963359.w300624, h.w445813 p w963359 hε hu, h.w445813 p w963359 hε hu, h.w445813 p w963359 hε hu,
    map_inf, h.w030924, h.A.w373948]
  unfold w121190
  rw [v747052.Sub.v584414]
  have huc : u κ ≤ (u κ').v663963 (v675756 h.ω t) :=
    v747052.Sub.w122697.1 (w458782 _ _ (h.w483140 _) hε hu t)
  exact le_antisymm
    (le_inf (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
      (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans huc)))
    (le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
      (inf_le_left.trans inf_le_right))

theorem w058016 (ε : ℕ → 𝓞 L) (hε : w265047 p.1.P ε) (w316566 : ∀ N : ℕ, ε N - 1 ∈ p.1.v113605 ^ N)
    (hε0 : ∀ (N : ℕ) (w946848 : Ideal (𝓞 L)), w946848.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ w946848 → w946848 ≠ p.1.v113605 →
      ε N ∈ w946848 ^ N)
    (hu : w581611 (h.A.pl p.1.P).T h.ω ε u) (hu' : w581611 (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.v113605) = (p.1.P : ℕ) ^ f) {κ κ' : Type} [Fintype κ] [Fintype κ'] (S : h.W.M.Sub κ) (S' : h.W.M.Sub κ') :
    h.w112163 p w963359 (S.w530411 S' : h.W.M.Sub (κ ⊕ κ')) = (h.w112163 p w963359 S).w530411 (h.w112163 p w963359 S') := by
  classical
  have htop : h.w112163 p w963359 (⊤ : h.W.M.Sub (κ ⊕ κ')) = w963359.T'.o.pow (κ ⊕ κ') := by
    apply (w963359.J _).injective
    rw [h.w445813 p w963359 hε hu, w963359.w036267, map_top, h.A.w557385]
    exact inf_eq_right.2 (w918381 (h.A.pl p.1.P).T h.ω (h.w483140 p.1.P) hε hu).1.2.1
  have hsplit : (S.w530411 S' : h.W.M.Sub (κ ⊕ κ')) =
      ⊤ ⊓ S.v663963 (toF (w996693 (𝓞 L) (Sum.inl : κ → κ ⊕ κ'))) ⊓
        S'.v663963 (toF (w996693 (𝓞 L) (Sum.inr : κ' → κ ⊕ κ'))) := by
    rw [top_inf_eq, v747052.Sub.w747032, toF, toF, w973575, w973575]
  have hc1 : w963359.iso (κ ⊕ κ') (((w963359.iso κ).symm (h.w112163 p w963359 S)).v663963 (w996693 (𝓞 L) (Sum.inl : κ → κ ⊕ κ'))) =
      (h.w112163 p w963359 S).v663963 (w996693 ℤ (Sum.inl : κ → κ ⊕ κ')) := by
    rw [← w973575 (Int.castRingHom (𝓞 L)), ← tov129527, w963359.w798789, OrderIso.apply_symm_apply]
  have w009678 : w963359.iso (κ ⊕ κ') (((w963359.iso κ').symm (h.w112163 p w963359 S')).v663963 (w996693 (𝓞 L) (Sum.inr : κ' → κ ⊕ κ'))) =
      (h.w112163 p w963359 S').v663963 (w996693 ℤ (Sum.inr : κ' → κ ⊕ κ')) := by
    rw [← w973575 (Int.castRingHom (𝓞 L)), ← tov129527, w963359.w798789, OrderIso.apply_symm_apply]
  have hpo := ((h.w817416 p w963359 ε hε w316566 hε0 hu hu' hcard S).1.w530411
    (h.w817416 p w963359 ε hε w316566 hε0 hu hu' hcard S').1).1
  rw [hsplit, h.w254706 p w963359 ε hε w316566 hε0 hu hu' hcard, h.w254706 p w963359 ε hε w316566 hε0 hu hu' hcard,
    htop, hc1, w009678, inf_assoc, ← v747052.Sub.w747032]
  exact inf_eq_right.2 hpo.2.1

theorem w715841 (ε : ℕ → 𝓞 L) (hε : w265047 p.1.P ε) (w316566 : ∀ N : ℕ, ε N - 1 ∈ p.1.v113605 ^ N)
    (hε0 : ∀ (N : ℕ) (w946848 : Ideal (𝓞 L)), w946848.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ w946848 → w946848 ≠ p.1.v113605 →
      ε N ∈ w946848 ^ N)
    (hu : w581611 (h.A.pl p.1.P).T h.ω ε u) (hu' : w581611 (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.v113605) = (p.1.P : ℕ) ^ f) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    w963359.iso κ' (((w963359.iso κ).symm (h.w112163 p w963359 S)).map t) ≤ h.w112163 p w963359 (S.map (toF t)) := by
  classical
  apply (w963359.J κ').le_iff_le.1
  rw [w963359.w330436, h.w445813 p w963359 hε hu, h.w445813 p w963359 hε hu, h.w638201]
  unfold w796711
  exact le_inf ((v747052.Sub.v146988 _ inf_le_left).trans (h.A.w536965 _ _ _))
    ((v747052.Sub.v146988 _ inf_le_right).trans (w458782 _ _ (h.w483140 _) hε hu t))

theorem w414184 (ε : ℕ → 𝓞 L) (hε : w265047 p.1.P ε) (w316566 : ∀ N : ℕ, ε N - 1 ∈ p.1.v113605 ^ N)
    (hε0 : ∀ (N : ℕ) (w946848 : Ideal (𝓞 L)), w946848.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ w946848 → w946848 ≠ p.1.v113605 →
      ε N ∈ w946848 ^ N)
    (hu : w581611 (h.A.pl p.1.P).T h.ω ε u) (hu' : w581611 (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.v113605) = (p.1.P : ℕ) ^ f) (a : w963359.T'.w696799 (w354531 v642603))
    (ha : ∀ (g : w354531 v642603) {κ : Type} [Fintype κ], ∀ S ∈ w963359.T'.C κ, w963359.J κ (a.app g S) = (h.A.w167406 p.1.P).app g (w963359.J κ S))
    (g : w354531 v642603) {κ : Type} [Fintype κ] (S : h.W.M.Sub κ) :
    a.app g (h.w112163 p w963359 S) = h.w112163 p w963359 ((h.W.act.hom g).app κ S) := by
  classical
  have hm := h.w156476 p w963359 hε hu S
  apply (w963359.J κ).injective
  rw [ha g _ hm, h.w445813 p w963359 hε hu, h.w445813 p w963359 hε hu,
    (h.A.w167406 p.1.P).v467638 g (h.A.w087250 _ _).1.1 (hu κ).1, h.A.w378212, ← h.w921794,
    w357603 _ _ (h.w483140 _) hε hu]

theorem w688281 (ε : ℕ → 𝓞 L) (hε : w265047 p.1.P ε) (w316566 : ∀ N : ℕ, ε N - 1 ∈ p.1.v113605 ^ N)
    (hε0 : ∀ (N : ℕ) (w946848 : Ideal (𝓞 L)), w946848.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ w946848 → w946848 ≠ p.1.v113605 →
      ε N ∈ w946848 ^ N)
    (hu : w581611 (h.A.pl p.1.P).T h.ω ε u) (hu' : w581611 (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.v113605) = (p.1.P : ℕ) ^ f) (U U' : h.W.M.Sub Unit) (hU : U ∈ h.W.v160903) (hU' : U' ∈ h.W.v160903) :
    h.w112163 p w963359 (U ⊔ U') = h.w112163 p w963359 U ⊔ h.w112163 p w963359 U' := by
  classical
  apply (w963359.J Unit).injective
  rw [w963359.w212504, h.w445813 p w963359 hε hu, h.w445813 p w963359 hε hu, h.w445813 p w963359 hε hu, map_sup,
    h.w834785 p.1.P hU hU']
  exact w814697 _ _ (h.w483140 _) hε hu hu' _ _ (h.A.w087250 _ _).1.1 (h.w590016 _ _)
    (h.A.w087250 _ _).1.2.1 (h.A.w087250 _ _).1.1 (h.w590016 _ _) (h.A.w087250 _ _).1.2.1

def w398937 (ε : ℕ → 𝓞 L) (hε : w265047 p.1.P ε) (w316566 : ∀ N : ℕ, ε N - 1 ∈ p.1.v113605 ^ N)
    (hε0 : ∀ (N : ℕ) (w946848 : Ideal (𝓞 L)), w946848.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ w946848 → w946848 ≠ p.1.v113605 →
      ε N ∈ w946848 ^ N)
    (hu : w581611 (h.A.pl p.1.P).T h.ω ε u) (hu' : w581611 (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.v113605) = (p.1.P : ℕ) ^ f) : v640539 L (𝓞 L) h.W.M p.1.P p.1.v113605 where
  inj := IsFractionRing.injective (𝓞 L) L
  w136977 := h.W.mass
  T := w963359.T'
  w874907 := w963359.w874907
  iso := w963359.iso
  w041358 := w963359.w041358
  iso_map := w963359.iso_map
  w798789 := w963359.w798789
  w091240 := w963359.w091240
  w859572 := w963359.w859572
  w875086 := w963359.w875086
  w616575 := w963359.w616575
  w049420 := w963359.w049420
  w878183 := w963359.w878183
  val := w963359.val
  w086193 := w963359.w086193
  w873817 := w963359.w873817
  scalar := w963359.scalar
  w199037 {κ} _ := ⟨h.w112163 p w963359, h.w221460 p w963359 ε hε w316566 hε0 hu hu' hcard⟩
  w087250 S := h.w817416 p w963359 ε hε w316566 hε0 hu hu' hcard S
  w789482 S S' := h.w058016 p w963359 ε hε w316566 hε0 hu hu' hcard S S'
  w373948 t S S' := h.w254706 p w963359 ε hε w316566 hε0 hu hu' hcard t S S'
  w536965 t S := h.w715841 p w963359 ε hε w316566 hε0 hu hu' hcard t S

end Ext

end w883580.Field
