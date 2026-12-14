import P.M17472
import P.M72129

set_option autoImplicit false
noncomputable section
namespace w399838.w424436.w529085
open w581521 w581521.LT.A Matrix w399838.w060607
variable {F G : Sc} {R : ℕ} {σ τ ι : Type} [Fintype σ] {M : ι → Matrix τ σ ℂ} {x : σ → ℂ}
theorem v569334 (lin : w013658 F) (b : w524132 R) (c : Fintype.card σ ≤ R) (m : ∀ a, w943200 R (M a)) (e : ∀ a, M a *ᵥ x = 0) :
    x ∈ Submodule.span ℂ {y | (∀ a, M a *ᵥ y = 0) ∧ w734571 (F R) y} := by
  refine Submodule.span_mono ?_ (((lin R σ (ι × τ) (of fun p => M p.1 p.2) 0 ⊤ b c
    (fun p => m p.1 p.2) fun _ => w031921 (w583709 b)).1 fun _ => ⟨trivial, fun _ => trivial⟩).1 x (funext fun p => congrFun (e p.1) p.2))
  exact fun _ h => ⟨fun a => funext fun i => congrFun h.1 (a, i), h.2.1⟩
theorem w145165 (lin : w013658 F) (b : w524132 R) (c : Fintype.card σ ≤ R) (m : ∀ a, w943200 R (M a)) (v : ∀ a, w734571 R (M a *ᵥ x))
    (u : ∀ y, (∀ a, M a *ᵥ y = 0) → y = 0) : w734571 (F R) x := by
  obtain ⟨y, e, s, -⟩ := ((lin R σ (ι × τ) (of fun p => M p.1 p.2) (fun p => (M p.1 *ᵥ x) p.2) ⊤ b c
    (fun p => m p.1 p.2) fun p => v p.1 p.2).1 fun _ => ⟨trivial, fun _ => trivial⟩).2 x rfl
  rwa [sub_eq_zero.1 (u (x - y) fun a => (mulVec_sub _ _ _).trans (sub_eq_zero.2 (funext fun i => (congrFun e (a, i)).symm)))]
theorem ext (a2 : w810138.F.w410957) (h : w961495 F G) (lin : w013658 F) (bas : w228005 F) (w537204 : w705646 F) : w745613 G := fun D E' r A P R s _ sp E cm le sf => by
  obtain ⟨s, w419095⟩ := w428210.1 s
  have g := h.1
  have b := w244288 g s.1
  have u : ∀ k, R ≤ F^[k] R := fun k => up g R 0 k
  have c : ∀ k, Fintype.card (Fin D.n) ≤ F^[k] R := fun k => (Fintype.card_fin _).trans_le (s.2.1.trans (u k))
  have t : w279396 D.L E A P.e P.f P.c := { w881442 P with w470490 := fun i k => le ((w881442 P).w470490 i k), w187845 := fun i k => le ((w881442 P).w187845 i k) }
  obtain ⟨π, p1, p2, w042049, w182631, w682313⟩ := w314679 D.mem P t cm
  obtain ⟨θ, w507880, ⟨Q, q0, w087246, q⟩, w010263, w742904, w321930, T, -, T1, w074002⟩ := ((w537204 R E s.1 sf).2.2.2.2 cm).2.2
  obtain ⟨a, a'⟩ := w066308 D.mem p1 p2 w042049
  have w160708 : ∀ i, w734571 R (Sum.elim P.e P.f i) ∧ π (Sum.elim P.e P.f i) = Sum.elim P.e P.f i :=
    Sum.forall.2 ⟨fun i => ⟨(sp.2 i).1, p2 _ (w706950 i)⟩, fun i => ⟨(sp.2 i).2, p2 _ (w582439 i)⟩⟩
  have w597129 : ∀ x, w734571 R x → w734571 (F^[5] R) (π x) := fun x v =>
    w145165 (F := F) (M := fun v : {v // w734571 (F^[2] R) v ∧ w734571 (F^[2] R) (π v)} => ad D.L ℂ v.1) lin (b 4) (c 4)
      (fun w => (w747043 g (s.mono (u 2)) w.2.1).mono (up g R 3 4))
      (fun w => (congrArg (w734571 _) (a w.1 x)).mpr (w036493 (F := F) g (s.mono (u 2)) w.2.2 (v.mono (u 2)))) fun y k => w950121 D.mem fun z => by
        have w253539 : π y = 0 := (a' y).1 fun i => k ⟨_, (w160708 i).1.mono (u 2), (w160708 i).2.symm ▸ (w160708 i).1.mono (u 2)⟩
        have w247127 : z - π z ∈ Submodule.span ℂ {y | (∀ i, ad D.L ℂ (Sum.elim P.e P.f i) *ᵥ y = 0) ∧ w734571 (F^[2] R) y} :=
          v569334 (F := F) lin (b 1) (c 1) (fun i => w747043 (F := F) g s (w160708 i).1) ((a' _).2 (by rw [map_sub, p2 _ (p1 z), sub_self]))
        have w187560 : B D.L y (z - π z) = 0 := (Submodule.span_le (p := LinearMap.ker (B D.L y))).2 (fun w m => (v365672 _ _).trans (neg_eq_zero.2
          (k ⟨w, m.2, by rw [(a' w).1 m.1]; exact fun _ => w031921 (w583709 (b 2))⟩))) w247127
        rwa [map_sub, a, w253539, map_zero, LinearMap.zero_apply, sub_zero] at w187560
  obtain ⟨n, w533896, β, sβ⟩ := bas _ _ (LT.A.w892023 π θ (F R)) (b 7) (c 7) (by
    rintro _ ⟨k, l, j, rfl⟩ i
    refine w063907 (F := F) g (b 6) ?_ (w758391 (w597129 _ (w337737 s.1 j) i) (up g R 5 6))
    have := w669405 (s := Finset.range k) (f := fun _ => θ) g (b 1) ((Finset.card_range k).trans_le l) fun _ _ => ⟨Q, q0, w087246, q⟩
    rw [Finset.prod_const, Finset.card_range] at this
    exact w758391 this (up g R 2 6))
  obtain ⟨L, φ, Θ, ι, ⟨e1, e2, w694113, w033666, w574061⟩, em, pt, w669737, P', f1, f2, w207706, w816711⟩ := w792679 a2 D.mem P cm t p1 p2 w042049 w182631 w682313 w507880 w010263 w742904 w321930 T1 w074002
    ((Polynomial.natDegree_le_of_dvd (minpoly.isIntegrallyClosed_dvd w010263 q.2) q0).trans w087246) β
  have w574585 : w943200 (F^[8] R) Θ := fun i j => e1 i j ▸ sβ j i
  have w942729 : ∀ v, (∀ ρ, w734571 (F^[10] R) (Θ *ᵥ S ρ v)) → w734571 (F^[11] R) v := fun v k =>
    w145165 (F := F) (M := fun ρ : w509195 => Θ.map ρ.symm) lin (b 10) ((Fintype.card_fin _).trans_le (w533896.trans (up g R 8 10)))
      (fun ρ => (w574585.map ρ.symm.toRingHom).mono (up g R 8 10))
      (fun ρ i => by rw [← w225435 ρ v, ← w768181]; exact w174985 ρ.symm.toRingHom (k ρ i))
      fun y k => e2 y fun ρ => by_contra fun d => w699584 (σ := ρ.symm) d (by rw [w768181, w225435, k])
  have s1 : ∀ {k} (ρ : w509195) (j : Fin k), S ρ (Pi.single j 1) = Pi.single j 1 := fun ρ j => w856003 j ▸ w536808 ρ _
  have w174531 := (Int.castRingHom ℂ).injective_int
  have w848444 : w943200 (F^[11] R) φ := fun i j => w661304 (Int.castRingHom ℂ) w174531 (by
    have := w942729 (w977481 φ *ᵥ Pi.single j 1) (fun ρ => by rw [w033666, s1]; exact (w597129 _ (w337737 s.1 j)).mono (up g R 5 10)) i
    rwa [mulVec_single_one] at this)
  have sι : ∀ x, w734571 R x → w734571 (G R) (ι x) := fun x v => (w942729 _ fun ρ => by
    rw [w574061]
    split_ifs
    exacts [(w597129 _ fun i => w174985 ρ.toRingHom (v i)).mono (up g R 5 10), fun _ => w031921 (w583709 (b 10))]).mono (h.v858917 R 11)
  have sc : ∀ i k j, w123946 (F^[11] R) (L.c i k j : ℂ) := fun i k j => by
    have := w942729 (B L (Pi.single i 1) (Pi.single j 1)) (fun ρ => by
      rw [w694113, s1, s1, mulVec_single_one, mulVec_single_one]
      exact w036493 (F := F) g (s.mono (u 8)) (w574585 · i) (w574585 · j)) k
    simpa [w532108, ad, Pi.single_apply] using this
  refine ⟨⟨n, L, _, pt⟩, φ, w428210.2 ⟨w812906.mono (h.v858917 R 11) ⟨b 11, w533896.trans (up g R 8 11), fun i k j => w309205 (w661304 (Int.castRingHom ℂ) w174531 (sc i k j))⟩,
    (w931953 g (b 11) (c 11) (w848444.map (Int.castRingHom ℝ)) (w419095.mono (u 11))).mono (h.v858917 R 12)⟩, w848444.mono (h.v858917 R 11), em, rfl,
    w669737.trans (Submodule.span_mono ?_), P', f1, f2, sf.mono (h.v858917 R 0), fun i => ?_⟩
  · exact fun _ ⟨ω, x, p, q⟩ => ⟨ω, p, x, q⟩
  rw [w207706, w816711]
  exact (sp.2 i).imp (sι _) (sι _)
end w399838.w424436.w529085
