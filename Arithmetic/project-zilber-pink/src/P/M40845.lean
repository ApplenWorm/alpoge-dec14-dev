import P.M17472
import P.M87432

set_option autoImplicit false
noncomputable section
namespace w399838.w424436.w882135
open w581521 Matrix w399838.w060607 Submodule IntermediateField
open w581521.Top (w559729 v930451)
open w581521.w933418.w959494 (w039537 T w375368 w867925 w102254 w407080 w415729 w350270 w678284 w641148)
variable {F G : Sc} {R : ℕ} {D : w063846} {E : w559729} {p : v930451 D E}

theorem w080299 (g : w265480 F) (al : p.v783589) (s : w224615 D R) : w496833 (F (F R)) (w039537 (T p)) := fun x m => by
  obtain ⟨sl, w743629⟩ := w428210.1 s
  have z := (K.v783589.w153067 (Fin D.n) (F R) (Set.range fun q : w509195 × Fin D.n => ad D.L ℂ (LT.A.S q.1 (v337716 D.y₀)) q.2) (w774495 g s.1)
    ((Fintype.card_fin _).trans_le (sl.2.1.trans (w389279 g R))) (by
      rintro _ ⟨q, rfl⟩ k
      exact w747043 g sl (fun i => w174985 q.1.toRingHom (w174985 Complex.ofRealHom (w743629 i))) q.2 k.1)).1
  have U : ∀ y : w295602 D.n ℚ, y ∈ w039537 (T p) ↔ ∀ l ∈ Set.range fun q : w509195 × Fin D.n => ad D.L ℂ (LT.A.S q.1 (v337716 D.y₀)) q.2,
      l ⬝ᵥ (fun i => (y i : ℂ)) = 0 := fun y => (w375368 al).trans ⟨fun h => Set.forall_mem_range.2 fun q => congrFun (h q.1) q.2,
    fun h σ => funext fun k => h _ ⟨(σ, k), rfl⟩⟩
  have d0 : ((∏ i, (x i).den : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => (x i).den_nz)
  rw [← inv_smul_smul₀ d0 x]
  refine Submodule.smul_mem _ _ ((AddSubgroup.closure_le (span ℚ {x ∈ w039537 (T p) | w734571 (F (F R)) x}).toAddSubgroup).2
    (fun y a => subset_span (s := {x ∈ w039537 (T p) | w734571 (F (F R)) x}) ⟨(U y).2 a.1, fun i => ?_⟩)
    (z _ ((U _).1 (Submodule.smul_mem _ _ m)) fun i => ?_))
  · have := (a.2 i).2
    rw [← Rat.coe_int_num_of_den_eq_one (a.2 i).1] at this ⊢
    exact w511838 (le_trans (by exact_mod_cast this) (Int.ofNat_le.2 (w476376 g (F R) (k := 1)))) (w583709 (w774495 g (w774495 g s.1)))
  · obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem (fun i => (x i).den) (Finset.mem_univ i)
    rw [Pi.smul_apply, smul_eq_mul, e, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, ← Int.cast_natCast, ← Int.cast_mul]
    exact Rat.den_intCast _
theorem pre (a2 : w810138.F.w410957) (g : w265480 F) (w145165 : w121271 F) (w460362 : w007165 F) (s : w224615 D R) (al : p.v783589) (n0 : 0 < D.n) :
    w179994 (F^[5] R) D E v930451.v783589 := by
  obtain ⟨𝔱, b⟩ := w641148 a2 D ⟨E, p, al⟩
  obtain rfl := w867925 a2 al b
  have sl := (w428210.1 s).1
  have t := w080299 g al s
  obtain ⟨j⟩ : Nonempty (Fin p.m) := by_contra fun z => by
    have := not_nonempty_iff.1 z
    have e := p.sum.1
    rw [iSup_of_empty] at e
    exact one_ne_zero (congrFun ((Submodule.mem_bot ℚ).1 (e.ge (Submodule.mem_top (x := 1)))) ⟨0, n0⟩)
  have sf : v785579 (F^[4] R) E := w415729 a2 (adjoin_le_iff.2 fun _ a => a.1) j ⟨0, (p.P j).w133764.2⟩ t (fun a m => m.1) fun a m l lE e =>
    subset_adjoin _ _ ⟨lE, (w145165 _ _ (w244288 g s.1 3) ((Fintype.card_fin _).trans_le (sl.2.1.trans (up g R 0 3)))).2 _ l _
      (w747043 g (sl.mono (up g R 0 2)) fun i => w174985 (Rat.castHom ℂ) (m.2 i)) ((p.P j).mem _).1 e⟩
  choose P' hP using fun j => w460362 D _ D.y₀ E _ _ _ (p.P j) _ E (sl.mono (up g R 0 4)) b.1 (w102254 b) (t.mono (up g R 2 4)) sf
    fun a m i => w407080 a2 m j i
  refine ⟨w959608 (up g R 0 5) s, sf.mono (up g R 4 5), { p with
    P := P'
    w698839 := fun j => ⟨w350270 (p.w698839 j).1 (hP j).2.2, (p.w698839 j).2.1, (p.w698839 j).2.2.1, (hP j).2.1 ▸ (p.w698839 j).2.2.2⟩ },
    fun j => ?_, fun j => (hP j).1⟩
  show ∀ σ μ, w581521.Lie.w464435 (p.A j) ((P' j).μ σ) μ → ∃ σ', (P' j).μ σ' = μ
  rw [(hP j).2.1]
  exact al j
theorem w996693 (a2 : w810138.F.w410957) (h : w961495 F G) (w145165 : w121271 F) (w460362 : w007165 F) : w243879 G := fun D R s sl => by
  have g := h.1
  have w475049 : ∀ 𝔱, w933418.w524132 D D.y₀ 𝔱 → w545581 (G R) D D.y₀ 𝔱 := let ⟨_, _, al⟩ := sl; fun 𝔱 b =>
    ⟨w959608 (h.v858917 R 0) s, b, (w867925 a2 al b).symm ▸ (w080299 g al s).mono (h.v858917 R 2), (w428210.1 s).2.mono (h.v858917 R 0)⟩
  have w824431 := fun E (p : v930451 D E) al n0 => (pre (p := p) a2 g w145165 w460362 s al n0).mono (h.v858917 R 5)
  refine ⟨(w641148 a2 D sl).imp w475049, w475049, D.n.eq_zero_or_pos.elim (fun n0 => ?_) fun n0 => sl.imp fun E ⟨p, al⟩ => w824431 E p al n0, w824431⟩
  have i : w123946 (G R) Complex.I := K.P.w962425 (s.1.trans (h.v858917 R 0)) 1 (by omega) (by simp)
  exact ⟨adjoin ℚ {Complex.I}, w959608 (h.v858917 R 0) s, adjoin.mono ℚ _ _ (Set.singleton_subset_iff.2 ⟨mem_adjoin_simple_self ℚ _, i⟩),
    ⟨0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
      w678284 (IsIntegral.of_pow two_pos (Complex.I_sq ▸ isIntegral_one.neg)),
      ⟨top_le_iff.1 fun x _ => (show x = 0 from funext fun i => (i.cast n0).elim0) ▸ Submodule.zero_mem _, fun j => j.elim0⟩,
      fun j => j.elim0⟩, fun j => j.elim0, fun j => j.elim0⟩

end w399838.w424436.w882135
