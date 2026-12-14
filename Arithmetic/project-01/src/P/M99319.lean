import P.M45289
import P.M79864

set_option autoImplicit false
namespace w675311.E
open MvPolynomial w419881.w688233 w419881.w351627 w341306.w618655.w935852 w590838

theorem w590838.w628094 (K : w032377) (mem : w484239) (w455305 : w813794) (w258717 : w073375) (can : w276865) (w347583 : w073693) {Γ : w632472} (D : Γ.α → w704127) {e : Γ.α → ℕ} (hs : w417231 Γ fun z => (D z).s)
    (hN : w417231 Γ fun z => (D z).N) (hn : w417231 Γ fun z => (D z).n) (hd : w417231 Γ fun z => (D z).d) (ha : w417231 Γ fun z => (D z).a) (hb : w417231 Γ fun z => (D z).b) (he : w417231 Γ e)
    (hG : w727035 Γ fun z => (D z).G) : w418122 Γ fun z => v090508 (D z).n (D z).d (D z).a (D z).b (e z) (D z).G := by
  have J := w616670 K (v873229 K hs)
  have V := w616670 K hN
  have c := w588168 K hN (v873229 K hn)
  have s := w347583 Γ _ J _ (fun z => (D z).G) hN hG _ _ _ c hd he
  have h1 := w464246 K (w968726 K (w220534 1) hd) (w968726 K (v873229 K hn) hN)
  have h2 := w465623 K J (Φ := fun z j => ((D z).G j).IsHomogeneous (D z).d) fun Θ τ m j hj =>
    ((mem.1 Θ _ (w864074 K m V)).2 (fun _ => Set.univ) _ _ (w512810 K Θ) (w076372 K (fun z => (D z).G) m hG hj) (w408590 K m hd)).2.2.1
  have h3 := ((w258717 Γ _ _ hs hN).2 _ ((w258717 Γ _ _ hs hN).1 (fun z => (D z).G) hG)).2.2
  have sg := (w455305.2 Γ _ J _ (fun z => (D z).G) hN hG).2 _ c
  have h4 := w465623 K V (Φ := fun z l => v251885 Set.univ (e z) (w939442 ((D z).N - ((D z).n + 1)) (D z).G) (X l ^ e z)) fun Θ τ m l hl => by
    have x := (w455305.1 Θ _ (w864074 K m V)).1 l hl
    exact mem.2.1 Θ _ (w864074 K m (w597710 K J (w917920 K (w354098 K J c) (w354098 K V c)))) _ (fun b => w939442 ((D (τ b)).N - ((D (τ b)).n + 1)) (D (τ b)).G) (w408590 K m hN)
      (w021605 K (fun z => w939442 ((D z).N - ((D z).n + 1)) (D z).G) m sg) (fun _ => Set.univ) _ _ (w512810 K Θ) (w408590 K m he) (((w455305.1 Θ _ (w864074 K m V)).2.2.1 _ _ x x).2.2.2.1 _ (w408590 K m he))
  have h5 := can Γ _ J _ (fun z => (D z).G) hN hG _ _ _ _ hn ha hb he
  exact (w464246 K h1 (w464246 K h2 (w464246 K h3 (w464246 K s.1 (w464246 K s.2 (v825352 K h4 h5))))) :)

theorem w756105 : w806945 → w484239 → w813794 → w073375 → w276865 → w073693 → w833130 := by
  intro f mem w455305 w258717 can w347583 Γ D k hs hN hn hd ha hb _ _ hk hG _ _
  have K := f.tow032377
  exact w664957 K hk (Φ := fun z e => v090508 (D z).n (D z).d (D z).a (D z).b e (D z).G) fun Δ σ m e he => w590838.w628094 K mem w455305 w258717 can w347583 (fun b => D (σ b)) (w408590 K m hs :) (w408590 K m hN :)
    (w408590 K m hn :) (w408590 K m hd :) (w408590 K m ha :) (w408590 K m hb :) he (w021605 K (fun z => (D z).G) m hG)
end w675311.E
