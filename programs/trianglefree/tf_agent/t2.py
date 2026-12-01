from lib import *
for k in range(2,9):
    adj=bip_control(k); print("bipctl k",k,"n",len(adj),"alpha",alpha(adj),"tree",tree_number(adj),"kappa",kappa(adj))
for k in range(2,8):
    adj=andrasfai(k); print("And",k,"n",len(adj),"alpha",alpha(adj),"tree",tree_number(adj),"kappa",kappa(adj))
